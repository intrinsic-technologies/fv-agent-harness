import Kernel.Proofs.FsSyscallPipe2Track
import Kernel.Proofs.UserImageRunActual
import Kernel.Proofs.ChildCreateReplySpec
import Kernel.Proofs.HighCertBulkPlan

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh (Tick SegEnd)
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l : Nat} {i : Fin 16} {Q : View → Prop}

theorem trackSegment (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (track : SlotModel.HighCert.ATrackTP w True SlotModel.SysTransition.ParkKeep
      (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    Resume.PlanCost e sig (Tick w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs ∧
        Frame (c6iMetalLayout.slotRange i).contains z.ram c.cpu.external) := by
  have planb := SlotModel.SysTransition.pipe2TrackPlan (C := True) (sig := sig) (j := l)
    he ready (.inl kc.segments) track kc.cs
  have paired := SlotModel.SysTransition.codeTicksAtPaired b planb hm hw
    SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic hw)
  refine ((paired.map (Q := Tick w e sig b) fun _ _ _ _ _ hit =>
    .inr (.inr ⟨SlotModel.SysTransition.ParkRich.tick hit.1,hit.2⟩)).history).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨pathB,_,res2,kc2⟩,_⟩⟩
  have seg := SegEnd.ofTrap kc body
    (pathB.map fun _ _ _ _ _ hit => (SlotModel.SysTransition.CodeCheck.control hit).1)
    (RunGuardCold.mxcsrSpan pathB fun hit => (SlotModel.SysTransition.CodeCheck.check hit).1.2)
    res2 kc2
  obtain ⟨_,_,_,_,_,_,z,out,rel,stable⟩ := res2
  exact ⟨seg.1,z,out,rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp,
    rel.pc,rel.regs,(UserImage.reads_frame hw stable i).mono fun _ hp => .inl hp⟩

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open SlotModel.FsRun.Pipe2 (AtCopy copyCalled copy_frameA pages_low)
open RunGuardCold.Fresh (Pipe2Keep boot_keep)
variable {m n : Ram} {x y : View} {c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
private theorem pairWritten {v0 v1 : BitVec 32}
    (stores : n = memStore (memStore m 0x123fed8 v0) 0x123fedc v1)
    (eq0 : v0.toNat = 2) (eq1 : v1.toNat = 3) (j : Nat) (hj : j < pairBytes.length) :
    peek n (0x123fed8 + bump j) = some pairBytes[j] := by
  have lt : j < 8 := hj
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rw [stores]
  unfold memStore
  rw [show List.range (32/8) = [0,1,2,3] by decide]
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.foldl_cons,List.foldl_nil,bump,peek_write,eq0,eq1,
      BitVec.ofNat_eq_ofNat,BitVec.reduceAdd,BitVec.reduceEq,↓reduceIte] <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem delivered {v0 v1 : BitVec 32}
    (stores : n = memStore (memStore m 0x123fed8 v0) 0x123fedc v1)
    (eq0 : v0.toNat = 2) (eq1 : v1.toNat = 3)
    (input : Frame Inputs n x.ram) (atCopy : AtCopy 1 x)
    (tree : UserState.Tree x.ram 1)
    (res : UserCopy.Bulk.Result true 1 x.regs[6] 0x123fed8 8 0x123fe80 0x202de3
      (copyCalled x) y) (zero : y.regs[0] = 0)
    (keep : Frame (Pipe2Keep 1) x.ram c.cpu.external)
    (slot : Frame (c6iMetalLayout.slotRange 1).contains y.ram c.cpu.external) :
    ProcessView.BytesAt c 1 x.regs[6].toNat pairBytes := by
  have pre : Frame (SlotInit.pages 1) x.ram (copyCalled x).ram :=
    (copy_frameA atCopy).mono fun _ hp => (pages_low 1 hp).2
  have post : Frame (SlotInit.pages 1) x.ram c.cpu.external :=
    keep.mono fun p hp => boot_keep (UserState.pages_area 1 p hp)
  intro j hj
  have lt : j < 8 := hj
  obtain ⟨p,addr,byte⟩ := res.bytes zero j lt
  have initial := (SlotModel.HighCert.address_pages tree pre).mp addr
  refine ⟨true,p,(SlotModel.HighCert.address_pages tree post).mpr initial,?_⟩
  change peek y.ram p = peek (copyCalled x).ram (0x123fed8 + bump j) at byte
  have bound : ((0x123fed8 : Addr) + bump j).toNat = 0x123fed8 + j :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  have untouched : ¬ Window 0x123fec8 8 (0x123fed8 + bump j) := by
    unfold Window
    omega
  have support : Inputs (0x123fed8 + bump j) :=
    .inl (.inr (.inl ⟨by omega,by omega⟩))
  exact (slot p (userByteAddress_in_slot addr)).trans (byte.trans
    ((copy_frameA atCopy _ untouched).trans ((input _ support).trans
      (pairWritten stores eq0 eq1 j hj))))

end Kernel.Proofs.Direct.ChildCreate
