import Kernel.Proofs.ConsoleRunBegin
import Kernel.Proofs.NicExecReport
import Kernel.Proofs.MacLog

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Fields (mac : MacAddr) (up : Bool) (count : Nat) (m : Ram) : Prop where
  flag : memLoad m 0x62a9d8 32 = if up then 1 else 0
  commands : (memLoad m 0x62a9e0 16).toNat = count
  source : up = true → ∀ j, j < 6 → peek m (0x62a9c6 + bump j) = some (baByte mac.toBytes j)

abbrev NicFields := Window 0x62a9c6 28

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b : PlatformState} {i count : Nat} {up : Bool} {mac : MacAddr} {m t : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldsArea : Inside NicFields 0x62a9c6 28 :=
  ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldsProtected (p : Addr) (hp : NicFields p) : Protected p := by
  unfold NicFields Window at hp
  unfold Protected Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldsStable (hw : valid w) (p : Addr) (hp : NicFields p) : Preserved w p := by
  have area : Inside Inputs 0x62a9c6 28 := by direct_guard []
  exact ⟨Inputs.stable hw (area.2.2 p hp.1 hp.2),fieldsProtected p hp⟩

theorem Fields.entry (atI : traceWith e sig b₀ i = b)
    (pub : PublishedStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (hist : MacLog.At w e sig b₀ i) :
    Fields w.deviceMac up
      (ramReadU16 b.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat b.cpu.external := by
  subst b
  refine ⟨?_,?_,?_⟩
  · rw [NicExec.flagLoad,pub.1]; cases up <;> rfl
  · rw [NicExec.countLoad]; rfl
  · intro on j hj
    have flag : ramReadU32 (traceWith e sig b₀ i).cpu.external MacLog.flag ≠ 0 := by
      rw [pub.1,on]; decide
    exact (hist.seen (hist.active (.inl flag) ⟨j,hj⟩)).1

omit [Kernel.Proofs.NetworkConfig] in
theorem Fields.frame (h : Fields mac up count m) (fr : Frame NicFields m t) :
    Fields mac up count t := by
  refine ⟨(fr.load (n := 32) (fieldsArea.sub 18 4 (by decide))).trans h.flag,
    congrArg BitVec.toNat (fr.load (n := 16) (fieldsArea.sub 26 2 (by decide))) |>.trans h.commands,?_⟩
  intro on j hj
  exact (fr _ (fieldsArea.byte j (by omega))).trans (h.source on j hj)

omit [Kernel.Proofs.NetworkConfig] in
theorem flagFrame (fr : Frame NicFields m t) :
    ramReadU32 t KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 m KernelLinkMap.pinned.nicOnlineFlag := by
  rw [← UInt32.toBitVec_inj,← NicExec.flagLoad,← NicExec.flagLoad]
  exact fr.load (n := 32) (fieldsArea.sub 18 4 (by decide))

end Kernel.Proofs.Direct.Console.Report
