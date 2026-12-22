import Kernel.Proofs.PrepMapUsable
import Kernel.Proofs.PrepMapReserved
import Kernel.Proofs.PrepMapStatus

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Iteration
variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {e : Entry} {i : Nat}

def cost (l : Loader) (e : Entry) :=
  21 + ((if e.2 = 1 then Usable.cost e else Reserved.cost l e) + 7)

theorem one (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (p : Head l m i (Scan.atCut l i) x) :
    PrepCert.Cert w l (cost l e) x (Counted l m (i+1) (Scan.atCut l (i+1))) := by
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  have seen := Scan.seen h (Nat.le_of_lt hi)
  rw [Scan.atCut_step atIndex]
  unfold cost
  by_cases kind : e.2 = 1
  · rw [ite_eq_left kind]
    exact (readRange h seen atIndex p).bind fun _ r =>
      (Usable.run h atIndex kind r).bind fun _ a => countTail h atIndex a
  · rw [ite_eq_right kind]
    exact (readRange h seen atIndex p).bind fun _ r =>
      (Reserved.run h atIndex kind r).bind fun _ a => countTail h atIndex a

theorem through (w : InitialWorld) (l : Loader) (env : PlatformEnv)
    (i : Nat) (hi : i < l.entries.length) :
    ∃ n, ∀ (m : Ram) (x : View), l.Valid w env m → Head l m 0 Scan.start x →
      PrepCert.Cert w l n x (Counted l m (i+1) (Scan.atCut l (i+1))) := by
  induction i with
  | zero =>
    refine ⟨cost l l.entries[0],?_⟩
    intro m x h p
    exact one h (List.getElem?_eq_getElem hi) p
  | succ i ih =>
    obtain ⟨k,prev⟩ := ih (by omega)
    refine ⟨k + (5 + cost l l.entries[i+1]),?_⟩
    intro m x h p
    exact (prev m x h p).bind fun _ c =>
      (backEdge h hi c).bind fun _ a => one h (List.getElem?_eq_getElem hi) a

theorem run (w : InitialWorld) (l : Loader) (env : PlatformEnv) :
    ∃ n, ∀ (m : Ram) (x : View), l.Valid w env m → Head l m 0 Scan.start x →
      PrepCert.Cert w l n x (Exhausted l m (Scan.atCut l l.entries.length)) := by
  by_cases hl : 0 < l.entries.length
  · obtain ⟨k,prev⟩ := through w l env (l.entries.length - 1) (by omega)
    have last : l.entries.length - 1 + 1 = l.entries.length := by omega
    rw [last] at prev
    exact ⟨k + 2, fun m x h p => (prev m x h p).bind fun _ c => exitEdge h c⟩
  · exact ⟨0,fun _ _ h _ => False.elim (hl (map_length h).1)⟩

end Iteration

theorem validate (w : InitialWorld) (l : Loader) (env : PlatformEnv) :
    ∃ n, ∀ x : View, l.Valid w env x.ram → Stack x.ram → x.pc = 0x20a533 →
      x.regs[4] = 0x123fef0 → x.regs[5] = 0x123fff0 → x.regs[15] = l.info →
      Stored x.ram 0x123ff30 (infoRange l) →
      PrepCert.Cert w l n x (Status.Ready l x.ram (Scan.atCut l l.entries.length)) := by
  obtain ⟨k,loop⟩ := Iteration.run w l env
  refine ⟨Setup.cost l + (k + Status.cost l),?_⟩
  intro x h stack ip sp bp info pair
  exact (Setup.run h stack ip sp bp info pair).bind fun _ a =>
    (loop x.ram _ h a).bind fun _ b => Status.run h (Scan.seen h (Nat.le_refl _)) b

end Kernel.Proofs.Direct.PrepMap
