import Kernel.Proofs.RoleLoaderRetain
import Kernel.Proofs.RoleLoaderMapLoop
import Kernel.Proofs.RegistryPaths

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ImageKeep (i : Fin 16) (p : Addr) :=
  ¬ Window 0x123fdf0 296 p ∧ ¬ UserMap.leaves i p ∧
  ¬ Window (UserMap.countAddr i).toNat 8 p ∧ ¬ (c6iMetalLayout.slotRange i).contains p

variable {w : InitialWorld} {r : Role} {x y z : View} {i : Fin 16} {p info : Addr}
  {m n : Ram} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.load (h : ImageKeep i p) : ProcRecovery.Load.outside i 0x123fef0 p := by
  refine ⟨?_,?_,h.2.2.1,?_⟩
  · have lo := h.1
    simp only [Window,BitVec.reduceToNat] at lo ⊢
    omega
  · intro hit
    apply h.2.1
    have := (SlotMap.table_geometry i (p := 3) (by decide)).1
    unfold ProcRecovery.Load.entries Window at hit
    unfold UserMap.leaves Window
    omega
  · intro hit
    apply h.2.2.2
    have size : ∀ j : Fin 16, 0x2000000 ≤ c6iMetalLayout.slotSize j := by decide +kernel
    have := size i
    unfold ProcRecovery.Load.data Window at hit
    change (c6iMetalLayout.slotBase i).toNat ≤ p.toNat ∧
      p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.map (h : ImageKeep i p) : OffStackMap i 0x123fef0 p := by
  refine ⟨?_,h.2⟩
  have lo := h.1
  simp only [Window,BitVec.reduceToNat] at lo ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.role (h : AcrossRole i p) : ImageKeep i p := by
  refine ⟨?_,h.high.1,h.count,h.high.2⟩
  have := h.range
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.low (lo : p.toNat < 0x123fdf0 ∨
    0x123ff18 ≤ p.toNat ∧ p.toNat < 0x1a00000)
    (out : ¬ Window (UserMap.countAddr i).toNat 8 p) : ImageKeep i p := by
  have := (SlotInit.bounds i 3 (by decide)).1
  refine ⟨?_,?_,out,?_⟩
  · unfold Window; omega
  · unfold UserMap.leaves Window; omega
  · intro hit; have := UserState.slot_high (s := i) hit; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.common (i : Fin 16) (h : Common p) : ImageKeep i p := by
  unfold Common Area at h
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.loading (i : Fin 16) (h : Registry.loadingBytes p) : ImageKeep i p := by
  have := Registry.loading_bounds h
  exact ImageKeep.low (by omega)
    (Registry.loading_outside_reset i (bp := 0x123fef0) (by decide) h).2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.memory (h : Registry.outsideSlot i p ∨ Window 0x121ffd0 48 p) :
    ImageKeep i p := by
  rcases h with h | h
  · have := Registry.slot_bounds h.1
    refine ⟨?_,h.2.1,?_,h.2.2⟩
    · unfold Window; omega
    · rw [UserMap.count_nat]; unfold Window; omega
  · unfold Window at h
    exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.args (i : Fin 16) (h : ExecArgBytes p) : ImageKeep i p := by
  unfold ExecArgBytes Window at h
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.caller (i : Fin 16) (h : Window 0x123ff18 184 p) : ImageKeep i p := by
  unfold Window at h
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.root (i : Fin 16) : Inside (ImageKeep i) (proc i + 728) 8 := by
  have := proc_nat i
  have pos : (proc i + 728).toNat = (proc i).toNat + 728 := addr_sum _ 728 (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

theorem RoleData.image_frame (d : RoleData w k m) (f : Frame (ImageKeep i) m n)
    (tree : UserState.Tree n i) (back : UserRun.SlotBacked n i) (pres : Present n) :
    RoleData w k n :=
  d.frame (f.mono fun _ => ImageKeep.common i)
    (d.rows.frame (f.mono fun _ => ImageKeep.loading i))
    (d.memory.replace tree back (f.mono fun _ => ImageKeep.memory)) pres

omit [Kernel.Proofs.NetworkConfig] in
theorem MapState.boot_frame (a : MapState i 0x123fef0 info m k n) :
    Frame (ImageKeep i) m n :=
  a.frame.mono fun _ => ImageKeep.map

theorem MapState.boot_data (a : MapState i 0x123fef0 info m 256 n)
    (d : RoleData w k m) : RoleData w k n :=
  d.image_frame a.boot_frame a.tree a.back fun q hq => a.keep q (d.present q hq)

theorem LoadingElf.stack_input (h : LoadingElf w r x y)
    (f : Frame (ProcRecovery.Load.outside r.slot 0x123fef0) y.ram n)
    (layout : UserMap.LayoutWords n) (tree : UserState.Tree n r.slot)
    (back : UserRun.SlotBacked n r.slot) : StackInput r.slot 0 n := by
  obtain ⟨_,ready⟩ := h.ready
  obtain ⟨_,_,call⟩ := ready.calls
  exact ⟨layout,tree,back,StackPages.loaded ready.caller f call.installed⟩

theorem RetainedElf.mapped_frame (h : RetainedElf w r x y)
    (f : Frame (ProcRecovery.Load.outside r.slot 0x123fef0) y.ram z.ram)
    (a : MapState r.slot 0x123fef0 info z.ram 256 n) :
    Frame (AcrossRole r.slot) x.ram n :=
  h.frame.trans ((f.mono (fun _ => ImageKeep.load)).trans a.boot_frame |>.mono
    fun _ => ImageKeep.role)

end Kernel.Proofs.Direct.RoleLoader
