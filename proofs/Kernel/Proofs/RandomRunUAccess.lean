import Kernel.Proofs.RandomRunDispatch
import Kernel.Proofs.RandomRunZero
import Kernel.Proofs.UserCopyRunPreflight

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Args (m : Ram) (i : Fin 16) (va raw : Addr) (x : View) : Prop extends Caller x where
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  dst : x.regs[6] = va
  len : x.regs[2] = raw
  layout : UserMap.LayoutWords x.ram
  tables : Frame (SlotInit.pages i) m x.ram

noncomputable def permission (m : Ram) (i : Fin 16) (va raw : Addr) : Addr :=
  UserCopy.Access.result m true i va (bump (capped raw))

variable {m : Ram} {i : Fin 16} {va raw : Addr} {x y : View}

theorem AtAccess.request (h : Args m i va raw x) (a : AtAccess x y) :
    UserCopy.Access.Request m true i va (bump (capped raw)) 0x123fe90 0x206bf7 y := by
  have fr : Frame beforeGeneration x.ram y.ram := by
    rw [a.mem]
    refine ((UserCopy.saved_frame syscallStack x).mono fun _ hp => hp.1).trans ?_
    apply away _ 0x123fe98 _ (by decide)
    intro p hp f
    exact f.2 (by unfold Window at *; omega)
  refine ⟨a.caller,a.proc.trans h.proc,a.user.trans h.dst,?_,?_,h.layout.frame (fr.mono ?_),
    h.tables.trans (fr.mono ?_),by decide,by decide⟩
  · rw [a.length,h.len]
  · rw [UserCopy.Leaf.mode,a.write]; decide
  · intro p hp
    unfold UserMap.layoutArea beforeGeneration Window at *
    omega
  · intro p hp
    have area := UserState.pages_area i p hp
    unfold BootPT.area beforeGeneration Window at *
    omega

theorem AtCopy.request (h : Args m i va raw x) (a : AtCopy x y) :
    UserCopy.Bulk.Request m true i va (bump (capped raw)) 0x123fe50 0x206cf1 y := by
  have bound := capped_bound x.regs[2]
  refine ⟨a.bulk,a.proc.trans h.proc,a.dst.trans h.dst,?_,h.layout.frame (a.frame.mono ?_),
    h.tables.trans (a.frame.mono ?_),by decide,by decide⟩
  · rw [a.len,h.len]
  · intro p hp
    unfold UserMap.layoutArea protectedByCall Rng.OutsideState outsideBuffer Window at *
    omega
  · intro p hp
    have area := UserState.pages_area i p hp
    unfold BootPT.area protectedByCall Rng.OutsideState outsideBuffer Window at *
    omega

theorem checkAccess (m : Ram) (i : Fin 16) (va raw : Addr) :
    ∃ cost, ∀ {x}, Args m i va raw x → Cert cost x (Checked x (permission m i va raw)) := by
  obtain ⟨n,run⟩ := UserCopy.Access.uaccess_frame m true i va (bump (capped raw))
  refine ⟨17+(n+4),?_⟩
  intro x h
  refine (start h.toCaller).bind fun _ a => ?_
  exact (run (a.request h)).bind fun _ p => checked h.toCaller a p

theorem accessDenied (bad : permission m i va raw ≠ 0) :
    ∃ cost, ∀ {x}, Args m i va raw x → Cert cost x (Denied x) := by
  obtain ⟨n,check⟩ := checkAccess m i va raw
  refine ⟨n+8,?_⟩
  intro x h
  exact (check h).bind fun _ q => denied q bad

theorem accessGranted (ok : permission m i va raw = 0) :
    ∃ cost, ∀ {x}, Args m i va raw x → Cert cost x (AtCopy x) := by
  obtain ⟨n,check⟩ := checkAccess m i va raw
  refine ⟨n+toCopyCost (capped raw),?_⟩
  intro x h
  refine (check h).bind fun _ q => ?_
  rw [ok] at q
  rw [← h.len]
  exact toCopy q

end Kernel.Proofs.Direct.RandomRun
