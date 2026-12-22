import Kernel.Proofs.FamilyExecCommitSegmentPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip20185a
slot_rule RoleLoader.ip20185e
slot_rule RoleLoader.ip201865
slot_rule RoleLoader.ip20186c

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (proc proc_nat Written setBreak_bounds)
open Direct.UserAlloc (brkArea)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i v : Fin 16}
  {a b d f : PlatformState} {j n l t off len : Nat} {x y : View} {p endVa : Addr}

theorem ExecVectors.elfBounds (h : ExecVectors w e sig b i j a n t d) :
    (memLoad d.cpu.external 0x123fea8 64).toNat < 2^47 ∧
    0x100000000 ≤ (memLoad d.cpu.external 0x123feb0 64).toNat ∧
    (memLoad d.cpu.external 0x123feb0 64).toNat ≤ 0x102000000 := by
  obtain ⟨_,_,mapped,fr⟩ := h.origin
  have src := mapped.src.frame (fr.mono fun _ hp => .inl (.inr (.inr (.inl hp))))
    (sizes_of_table (fr.mono fun _ hp => .inl (.inr (.inl hp))))
  obtain ⟨_,_,_,_,_,entryHi,_,lo,hi⟩ := src.valid
  change (memLoad d.cpu.external 0x123fea8 64).toNat < 0x102000000 at entryHi
  change 0x100000000 < (memLoad d.cpu.external 0x123feb0 64).toNat at lo
  exact ⟨Nat.lt_trans entryHi (by decide),Nat.le_of_lt lo,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execBreakStores (pc : x.pc = 0x20185a) (bx : x.regs[3] = proc i)
    (info : x.regs[15] = 0x123fea8) (read : memLoad x.ram 0x123feb0 64 = endVa)
    (lo : 0x100000000 ≤ endVa.toNat) (hi : endVa.toNat ≤ 0x102000000) :
    PhysicalJournal.Cert 3 x (Written i endVa x) := by
  have rd : memLoad x.ram (x.regs[15]+8#64) 64 = endVa := by rw [info]; exact read
  have area := execProcessRange i
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20185a rfl unchanged rfl) with []
  · slot_guard [info]
  rw [rd]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20185e rfl unchanged rfl) with [bx]
  · exact area.sub 744 8 (by decide)
  · exact execProcessAvoid i 744 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201865 rfl unchanged rfl) with [bx]
  · exact area.sub 752 8 (by decide)
  · exact execProcessAvoid i 752 _ (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl,rfl,setBreak_bounds x.ram i lo hi⟩
  intro q hq keep
  simp at keep
  simp [Ne.symm keep]

omit [Kernel.Proofs.NetworkConfig] in
theorem execCommitZero (pc : x.pc = 0x20186c) (sp : x.regs[4] = 0x123fe50) :
    PhysicalJournal.Cert 1 x (fun y => y.pc = 0x20186f ∧ y.regs[4] = 0x123fe50 ∧
      y.regs[12] = 0 ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20186c rfl unchanged rfl)
    with [Direct.PrepCert.Form.xor32X]
  apply AvoidCert.done
  exact ⟨rfl,by simpa using sp,by simp,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecRestoreBytes.outside (hp : ExecRestoreBytes i p)
    (safe : off + len ≤ 688 ∨ 744 ≤ off ∧ off + len ≤ 760) :
    ¬ Window ((proc i).toNat + off) len p := by
  rw [proc_nat]
  unfold Window
  rcases hp with (h | ⟨u,h⟩ | h | h | h) | ⟨u,ne,h⟩ | h
  · unfold Window at h; omega
  · unfold Window at h; omega
  · have := h.range; omega
  · rcases h with (h | h) | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
    all_goals first | omega | (unfold Window at h; omega)
  · unfold BootPT.area at h; omega
  · have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
    unfold Window at h; omega
  · unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execOtherBreak (hp : brkArea v p) (ne : v ≠ i) : ExecRestoreBytes i p :=
  .inr (.inl ⟨v,ne,by unfold brkArea Window at hp; unfold Window; omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem execBreakInput (hp : brkArea i p) : Inputs p :=
  ExecHeader.input (.resource (.inr ⟨i,.inr (.inr hp)⟩))

omit [Kernel.Proofs.NetworkConfig] in
theorem execBreakFrame (h : Written i endVa x y) :
    Frame (ExecRestoreBytes i) x.ram y.ram := by
  rw [h.mem]
  exact (Direct.RoleLoader.setBreak_frame _ _ _).mono fun _ hp => hp.outside (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem execBreakOwner (h : Written i endVa x y) : Schedule.owner y.ram = Schedule.owner x.ram := by
  rw [h.mem]
  have base := proc_nat i
  apply (Direct.RoleLoader.setBreak_frame _ _ _).load
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
