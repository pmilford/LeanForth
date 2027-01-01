prelude
import Init.Tactics
/-! Lean's words for files, declared by hand over `Init.Tactics` alone, so that the macro of a small file can
use them without the rest of `Init` (tests/elab/elab_build.py; first made by the trust review of 2026-12-30). -/
inductive EOut (α : Type) where
  | ok : α → EOut α
  | error : PUnit.{1} → EOut α
inductive EMode where | read | write | writeNew | readWrite | append
opaque HP : NonemptyType.{0}
def EHandle : Type := HP.type
instance : Nonempty EHandle := HP.property
instance : Inhabited (EOut α) := ⟨.error ⟨⟩⟩
@[extern "lean_io_rename"] opaque IO.FS.rename (a b : @& String) (w : True) : EOut PUnit.{1}
@[extern "lean_io_remove_file"] opaque IO.FS.removeFile (a : @& String) (w : True) : EOut PUnit.{1}
@[extern "lean_io_prim_handle_mk"] opaque IO.FS.Handle.mk (a : @& String) (m : EMode) (w : True) : EOut EHandle
@[extern "lean_io_prim_handle_put_str"] opaque IO.FS.Handle.putStr (h : @& EHandle) (s : @& String) (w : True) : EOut PUnit.{1}
@[extern "lean_io_prim_handle_flush"] opaque IO.FS.Handle.flush (h : @& EHandle) (w : True) : EOut PUnit.{1}
@[noinline] def written (path text : String) (m : EMode) : String :=
  match IO.FS.Handle.mk path m True.intro with
  | .ok h => match IO.FS.Handle.putStr h text True.intro with
    | .ok _ => match IO.FS.Handle.flush h True.intro with | .ok _ => "written\n" | _ => "flush refused\n"
    | _ => "put refused\n"
  | _ => "open refused\n"
@[noinline] def opened (path : String) : String :=
  match IO.FS.Handle.mk path .read True.intro with | .ok _ => "opened\n" | _ => "read refused\n"
@[noinline] def moved (a b : String) : String :=
  match IO.FS.rename a b True.intro with | .ok _ => "moved\n" | _ => "move refused\n"
@[noinline] def removed (a : String) : String :=
  match IO.FS.removeFile a True.intro with | .ok _ => "removed\n" | _ => "remove refused\n"
@[extern "lean_io_metadata"] opaque System.FilePath.metadata (a : @& String) (w : True) : EOut EHandle
/-- The name is asked about and not opened. -/
@[noinline] def there (a : String) : String :=
  match System.FilePath.metadata a True.intro with | .ok _ => "there\n" | _ => "not there\n"
@[extern "lean_compacted_region_read"] opaque Lean.CompactedRegion.read {α : Type} (a : @& String) (d : @& Array Nat)
  (w : True) : EOut EHandle
@[extern "lean_io_read_dir"] opaque System.FilePath.readDir (a : @& String) (w : True) : EOut EHandle
/-- A module file read by its path, as `Lean.readModuleData` does it. -/
@[noinline] def region (a : String) : String :=
  match Lean.CompactedRegion.read (α := Nat) a (Array.mkEmpty 0) True.intro with | .ok _ => "read\n" | _ => "not read\n"
@[noinline] def listed (a : String) : String :=
  match System.FilePath.readDir a True.intro with | .ok _ => "listed\n" | _ => "not listed\n"
@[extern "lean_compacted_region_save"] opaque Lean.CompactedRegion.save {α : Type} (f : @& String) (key : Lean.Name)
  (d : @& α) (deps : @& Array Nat) (prev : Option Nat) (allow : Bool) (w : True) : EOut EHandle
@[noinline] def saved (a : String) : String :=
  match Lean.CompactedRegion.save a Lean.Name.anonymous "x" (Array.mkEmpty 0) none false True.intro with
  | .ok _ => "saved\n" | _ => "not saved\n"
@[noinline] def wrote (a : String) : String := written a "x" .write
@[noinline] def movedIn (a : String) : String := moved "absent.txt" a
/-- Told on the output. -/
@[noinline] def told (text : String) : String := written "/dev/stdout" text .write
@[noinline] def then' (a b : String) : String :=
  match String.decEq a "" with | .isTrue _ => a | .isFalse _ => b
