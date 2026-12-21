//! Files that are written once and then only read.

/// Map an immutable file read-only: callers only pass files that are
/// written atomically by rename and never changed in place.
pub fn map_immutable(file: &std::fs::File) -> std::io::Result<memmap2::Mmap> {
    // SAFETY: the file is never modified after it is renamed into place.
    unsafe { memmap2::Mmap::map(file) }
}

/// A content hash.
pub type Hash = [u8; 32];
