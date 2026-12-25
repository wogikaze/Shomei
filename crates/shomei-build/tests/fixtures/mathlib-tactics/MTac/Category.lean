import Mathlib

/-! `cat_disch` and `aesop_cat`. -/

open CategoryTheory

namespace MTac.Category

universe v u

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

theorem comp_id_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ 𝟙 Y ≫ g = f ≫ g := by cat_disch

theorem same {X : C} : 𝟙 X = 𝟙 X := by aesop_cat

theorem closes {X : C} : 𝟙 X = 𝟙 X := by rfl_cat

theorem hom_ext {X Y : C} (f g : X ≅ Y) (h : f.hom = g.hom) : f = g := by cat_disch

theorem map_twice (F : C ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = f ≫ g) :
    F.map (f ≫ g) = F.map f ≫ F.map g := by cat_disch

theorem nat_trans {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ α.app Y ≫ 𝟙 _ = α.app X ≫ G.map f := by aesop_cat

theorem iso_cancel {X Y : C} (e : X ≅ Y) : e.hom ≫ e.inv ≫ e.hom = e.hom := by cat_disch

theorem functor_ext_id (F : C ⥤ D) : F ⋙ 𝟭 D = F := by cat_disch

theorem used {X Y : C} (f g : X ⟶ Y) (h : f = g) : g = f := by aesop_cat (add norm h)

def twice (F : C ⥤ C) : C ⥤ C where
  obj X := F.obj (F.obj X)
  map f := F.map (F.map f)

theorem twice_map (F : C ⥤ C) {X Y : C} (f : X ⟶ Y) : (twice F).map f = F.map (F.map f) := rfl

end MTac.Category
