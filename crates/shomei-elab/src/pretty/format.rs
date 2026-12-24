//! Lean's `Std.Format`: documents of text, line breaks, nesting and flattening groups, and their layout at a given
//! width (`Format.pretty`, Wadler's "A Prettier Printer" as Lean implements it). Widths count characters.
use std::sync::Arc;

/// How a group puts in line breaks when it does not fit (`Format.FlattenBehavior`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flatten {
    /// Every `line` of the group breaks, or none does.
    AllOrNone,
    /// As few `line`s as possible break.
    Fill,
}

#[derive(Clone, Debug)]
pub enum Format {
    Nil,
    Line,
    /// Pad to the current indentation, or break when already past it; `true` pads even in a flattened group.
    Align(bool),
    Text(Arc<str>),
    Nest(i64, Arc<Format>),
    Append(Arc<Format>, Arc<Format>),
    Group(Arc<Format>, Flatten),
    Tag(u64, Arc<Format>),
}

/// The default width, 120 columns (`Format.defWidth`).
pub const DEF_WIDTH: usize = 120;
/// The default indentation, 2 (`Format.defIndent`).
pub const DEF_INDENT: i64 = 2;

impl Format {
    pub fn text(s: &str) -> Format {
        Format::Text(s.into())
    }
    pub fn nest(n: i64, f: Format) -> Format {
        Format::Nest(n, Arc::new(f))
    }
    pub fn group(f: Format) -> Format {
        Format::Group(Arc::new(f), Flatten::AllOrNone)
    }
    pub fn fill(f: Format) -> Format {
        Format::Group(Arc::new(f), Flatten::Fill)
    }
    pub fn tag(t: u64, f: Format) -> Format {
        Format::Tag(t, Arc::new(f))
    }
    pub fn append(self, o: Format) -> Format {
        Format::Append(Arc::new(self), Arc::new(o))
    }
    /// `join`: the formats one after the other.
    pub fn join(xs: impl IntoIterator<Item = Format>) -> Format {
        xs.into_iter().fold(Format::text(""), Format::append)
    }
    /// `joinSep`.
    pub fn join_sep(xs: Vec<Format>, sep: Format) -> Format {
        let mut it = xs.into_iter();
        let Some(first) = it.next() else { return Format::Nil };
        it.fold(first, |acc, x| acc.append(sep.clone()).append(x))
    }
    /// `bracket l f r`: `group (nest l.length (l ++ f ++ r))`.
    pub fn bracket(l: &str, f: Format, r: &str) -> Format {
        Format::group(Format::nest(l.chars().count() as i64, Format::text(l).append(f).append(Format::text(r))))
    }
    /// `paren`.
    pub fn paren(f: Format) -> Format {
        Format::bracket("(", f, ")")
    }
    /// `sbracket`.
    pub fn sbracket(f: Format) -> Format {
        Format::bracket("[", f, "]")
    }
    /// `bracketFill`.
    pub fn bracket_fill(l: &str, f: Format, r: &str) -> Format {
        Format::fill(Format::nest(l.chars().count() as i64, Format::text(l).append(f).append(Format::text(r))))
    }
    /// `nestD`.
    pub fn nest_d(f: Format) -> Format {
        Format::nest(DEF_INDENT, f)
    }
    /// `indentD`: a line and then `f`, nested by the default indentation.
    pub fn indent_d(f: Format) -> Format {
        Format::nest_d(Format::Line.append(f))
    }
    /// `isEmpty`: renders to no characters.
    pub fn is_empty(&self) -> bool {
        match self {
            Format::Nil | Format::Align(_) => true,
            Format::Line => false,
            Format::Text(s) => s.is_empty(),
            Format::Nest(_, f) | Format::Group(f, _) | Format::Tag(_, f) => f.is_empty(),
            Format::Append(a, b) => a.is_empty() && b.is_empty(),
        }
    }
    pub fn is_nil(&self) -> bool {
        matches!(self, Format::Nil)
    }

    /// `pretty`: the layout at `width`, wrapped lines indented by `indent`, the first line starting at `column`.
    pub fn pretty(&self, width: usize, indent: usize, column: usize) -> String {
        let mut st = State { out: String::new(), column };
        let item = Item { f: Arc::new(self.clone()), indent: indent as i64 };
        be(width, vec![Group { fla: Fla::Disallow, flb: Flatten::AllOrNone, items: vec![item] }], &mut st);
        st.out
    }
}

impl std::fmt::Display for Format {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.pretty(DEF_WIDTH, 0, 0))
    }
}

impl From<&str> for Format {
    fn from(s: &str) -> Format {
        Format::text(s)
    }
}

#[derive(Clone, Copy, Default)]
struct Space {
    found_line: bool,
    found_flattened_hard_line: bool,
    space: usize,
}

/// `merge`: `r1`, or when it neither overflows `w` nor ends at a line, `r2` measured on what is left.
fn merge(w: usize, r1: Space, r2: impl FnOnce(usize) -> Space) -> Space {
    if r1.space > w || r1.found_line {
        r1
    } else {
        let r = r2(w - r1.space);
        Space { space: r1.space + r.space, ..r }
    }
}

/// `spaceUptoLine`: the characters `f` takes up to its first line break (flattened lines count one), at most a
/// little past `w`; `m` is the room to the indentation an `align` pads to.
fn space_upto_line(f: &Format, flatten: bool, m: i64, w: usize) -> Space {
    match f {
        Format::Nil => Space::default(),
        Format::Line => {
            if flatten {
                Space { space: 1, ..Default::default() }
            } else {
                Space { found_line: true, ..Default::default() }
            }
        }
        Format::Align(force) => {
            if flatten && !force {
                Space::default()
            } else if (w as i64) < m {
                Space { space: (m - w as i64) as usize, ..Default::default() }
            } else {
                Space { found_line: true, ..Default::default() }
            }
        }
        Format::Text(s) => match s.find('\n') {
            Some(p) => Space { found_line: true, found_flattened_hard_line: flatten, space: s[..p].chars().count() },
            None => Space { space: s.chars().count(), ..Default::default() },
        },
        Format::Append(a, b) => merge(w, space_upto_line(a, flatten, m, w), |w2| space_upto_line(b, flatten, m, w2)),
        Format::Nest(n, f) => space_upto_line(f, flatten, m - n, w),
        Format::Group(f, _) => space_upto_line(f, true, m, w),
        Format::Tag(_, f) => space_upto_line(f, flatten, m, w),
    }
}

#[derive(Clone)]
struct Item {
    f: Arc<Format>,
    indent: i64,
}

/// `FlattenAllowability`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fla {
    Allow(bool),
    Disallow,
}

impl Fla {
    fn should_flatten(self) -> bool {
        self == Fla::Allow(true)
    }
}

/// A work group; its items are in reverse, the next one last.
#[derive(Clone)]
struct Group {
    fla: Fla,
    flb: Flatten,
    items: Vec<Item>,
}

/// `spaceUptoLine'` over the groups (innermost last) and their items, from the next item on: each measured with
/// the width left after the ones before it.
fn space_upto_line_groups(gs: &[Group], col: usize, w: usize) -> Space {
    let mut acc = Space::default();
    let mut left = w;
    for g in gs.iter().rev() {
        for i in g.items.iter().rev() {
            let r = space_upto_line(&i.f, g.fla.should_flatten(), left as i64 + col as i64 - i.indent, left);
            if r.space > left || r.found_line {
                return Space { space: acc.space + r.space, ..r };
            }
            left -= r.space;
            acc = Space { space: acc.space + r.space, ..r };
        }
    }
    acc
}

struct State {
    out: String,
    column: usize,
}

impl State {
    fn push(&mut self, s: &str) {
        self.out.push_str(s);
        self.column += s.chars().count();
    }
    fn newline(&mut self, indent: i64) {
        let indent = indent.max(0) as usize;
        self.out.push('\n');
        self.out.extend(std::iter::repeat_n(' ', indent));
        self.column = indent;
    }
}

/// `pushGroup`: a group of `items` on top of `gs`, flattened if it and what follows it up to the next line fit.
fn push_group(flb: Flatten, items: Vec<Item>, mut gs: Vec<Group>, w: usize, st: &State) -> Vec<Group> {
    let k = st.column;
    let g = Group { fla: Fla::Allow(flb == Flatten::AllOrNone), flb, items };
    let left = w.saturating_sub(k);
    let r = space_upto_line_groups(std::slice::from_ref(&g), k, left);
    let r2 = merge(left, r, |w2| space_upto_line_groups(&gs, k, w2));
    let fits = !r.found_flattened_hard_line && r2.space <= left;
    gs.push(Group { fla: Fla::Allow(fits), ..g });
    gs
}

/// `be`: render the work groups.
fn be(w: usize, mut gs: Vec<Group>, st: &mut State) {
    loop {
        let Some(g) = gs.last_mut() else { return };
        let Some(i) = g.items.pop() else {
            gs.pop();
            continue;
        };
        let (fla, flb) = (g.fla, g.flb);
        match &*i.f {
            Format::Nil => {}
            Format::Tag(_, f) => g.items.push(Item { f: f.clone(), ..i }),
            Format::Append(a, b) => {
                g.items.push(Item { f: b.clone(), indent: i.indent });
                g.items.push(Item { f: a.clone(), indent: i.indent });
            }
            Format::Nest(n, f) => g.items.push(Item { f: f.clone(), indent: i.indent + n }),
            Format::Text(s) => match s.find('\n') {
                None => st.push(s),
                Some(p) => {
                    st.push(&s[..p]);
                    st.newline(i.indent);
                    g.items.push(Item { f: Arc::new(Format::Text(s[p + 1..].into())), indent: i.indent });
                    // After a hard line break, whether to flatten the rest of the group is decided again; never
                    // outside a group.
                    if fla != Fla::Disallow {
                        let g = gs.pop().unwrap();
                        gs = push_group(flb, g.items, gs, w, st);
                    }
                }
            },
            Format::Line => match flb {
                Flatten::AllOrNone => {
                    if fla.should_flatten() {
                        st.push(" ");
                    } else {
                        st.newline(i.indent);
                    }
                }
                Flatten::Fill => {
                    let rest = gs.pop().unwrap();
                    // If the preceding fill item fit on its line, try to fit the next one too.
                    if fla.should_flatten() {
                        let tried = push_group(Flatten::Fill, rest.items.clone(), gs.clone(), w.saturating_sub(1), st);
                        if tried.last().unwrap().fla.should_flatten() {
                            st.push(" ");
                            gs = tried;
                            continue;
                        }
                    }
                    st.newline(i.indent);
                    gs = push_group(Flatten::Fill, rest.items, gs, w, st);
                }
            },
            Format::Align(force) => {
                if fla.should_flatten() && !force {
                } else if (st.column as i64) < i.indent {
                    let n = (i.indent - st.column as i64) as usize;
                    st.push(&" ".repeat(n));
                } else {
                    st.newline(i.indent);
                }
            }
            Format::Group(f, gflb) => {
                if fla.should_flatten() {
                    g.items.push(Item { f: f.clone(), ..i });
                } else {
                    let inner = vec![Item { f: f.clone(), ..i }];
                    gs = push_group(*gflb, inner, gs, w, st);
                }
            }
        }
    }
}
