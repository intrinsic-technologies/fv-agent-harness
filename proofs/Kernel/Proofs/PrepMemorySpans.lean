import Kernel.Proofs.PrepMapFacts
import Kernel.Proofs.LoaderSpanModule

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m : Ram}
variable {a : Addr} {i j : Nat} {bytes : ByteArray} {s t : PhysRange}

def limit (i : Nat) : Nat := if i = 2 then 0x800000 else 0x180000

theorem limits (hw : valid w) (x : Module l w m i a bytes) :
    bytes.size ≤ limit i ∧ (bytes.size = 0 → i = 2) := by
  have file := x.file
  have key := (key_length hw).1
  have keyFit := (key_length hw).2.1
  have serviceLo := hw.1.serviceElfValid.1
  have toolLo := hw.1.toolsElfValid.1
  have coreLo := hw.1.controllerElfValid.1
  have idx := (List.getElem?_eq_some_iff.mp file).choose
  unfold Loader.modules InitialWorld.bootModules at idx
  change i < 4 at idx
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · change some w.elfService = some bytes at file
    obtain rfl := Option.some.inj file
    exact ⟨hw.1.serviceElfValid.2.1,fun _ => by omega⟩
  · change some w.elfTools = some bytes at file
    obtain rfl := Option.some.inj file
    exact ⟨hw.1.toolsElfValid.2.1,fun _ => by omega⟩
  · change some (w.payload 3) = some bytes at file
    obtain rfl := Option.some.inj file
    exact ⟨show (w.payload 3).size ≤ 0x800000 by omega,fun _ => rfl⟩
  · change some w.elfController = some bytes at file
    obtain rfl := Option.some.inj file
    exact ⟨hw.1.controllerElfValid.2.1,fun _ => by omega⟩

def order (i : Nat) : Nat := if i = 2 then 3 else if i = 3 then 2 else i

theorem order_injective (ne : i ≠ j) : order i ≠ order j := by
  unfold order
  repeat' split
  all_goals omega

def normal (s : PhysRange) : PhysRange := if s.size = 0 then ⟨0,0⟩ else s

def stackSpan (l : Loader) (w : InitialWorld) (i : Nat) : PhysRange :=
  normal ((l.spans w)[order i]?.getD ⟨0,0⟩)

theorem stackSpan_of (lookup : (l.spans w)[order i]? = some s) :
    stackSpan l w i = normal s := by rw [stackSpan,lookup]; rfl

theorem stack_info (l : Loader) (w : InitialWorld) : stackSpan l w 0 = ⟨l.info,52⟩ := rfl

theorem stack_map (h : l.Valid w e m) :
    stackSpan l w 1 = ⟨l.map,24*l.entries.length⟩ := by
  have := (PrepMap.map_length h).1
  change normal ⟨l.map,24*l.entries.length⟩ = _
  exact ite_eq_right (show 24*l.entries.length ≠ 0 by omega)

theorem stack_mods (h : l.Valid w e m) :
    stackSpan l w 2 = ⟨l.mods,16*l.sources.length⟩ := by
  have := PrepMap.count h
  change normal ⟨l.mods,16*l.sources.length⟩ = _
  exact ite_eq_right (show 16*l.sources.length ≠ 0 by omega)

theorem stack_cmd (l : Loader) (w : InitialWorld) :
    stackSpan l w 3 = ⟨l.cmd,l.command.size+1⟩ := by
  change normal ⟨l.cmd,l.command.size+1⟩ = _
  exact ite_eq_right (Nat.succ_ne_zero _)

theorem stack_module (x : Module l w m i a bytes) :
    stackSpan l w (4+i) = normal ⟨a,bytes.size⟩ := by
  apply stackSpan_of
  rw [show order (4+i) = 4+i by simp only [order]; split <;> first | omega | split <;> omega]
  exact span_at x.source x.file

theorem stack_witness (h : l.Valid w e m) (hi : i < 4 + l.sources.length) :
    ∃ s, (l.spans w)[order i]? = some s := by
  have len : (l.spans w).length = 4+l.sources.length := by
    simp [Loader.spans,h.modules.1]
    omega
  have lt : order i < (l.spans w).length := by
    rw [len]
    unfold order
    split <;> first | omega | split <;> omega
  exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem stack_bound (h : l.Valid w e m) (hi : i < 4+l.sources.length) :
    (stackSpan l w i).base.toNat + (stackSpan l w i).size ≤ 0x40000000 := by
  obtain ⟨s,atIdx⟩ := stack_witness h hi
  rw [stackSpan_of atIdx]
  unfold normal
  split
  · decide
  · exact safe_bound (span_ok h atIdx).1

theorem stack_separate (h : l.Valid w e m) (hi : i < 4+l.sources.length) (hj : j < i) :
    (stackSpan l w i).disjoint (stackSpan l w j) := by
  obtain ⟨s,hs⟩ := stack_witness h hi
  obtain ⟨t,ht⟩ := stack_witness h (Nat.lt_trans hj hi)
  have sep := separate h hs ht (order_injective (Nat.ne_of_gt hj))
  rw [stackSpan_of hs,stackSpan_of ht]
  unfold normal
  split
  · exact .inl (Nat.zero_le _)
  split
  · exact .inr (Nat.zero_le _)
  exact sep

end Kernel.Proofs.Direct.PrepMemory
