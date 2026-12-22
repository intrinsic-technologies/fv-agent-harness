import Kernel.Proofs.FamilyFilesCopyPlan
import Kernel.Proofs.FamilyFilesLeaf
import Kernel.Proofs.NicAdminGetcwdEndAt
import Kernel.Proofs.PrepQuietReadCopyGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAt BodyKeep)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c d : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip r : Addr}
    {x y : View} {m u : Ram} {rs : Direct.ProcessRun.Regs}

structure CopyContext (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a : PlatformState) : Prop where
  ready : HighCert.Ready w e a
  resident : SysRead.Resident a.cpu.external i

theorem CopyContext.after (ctx : CopyContext w e i a) (s : SegEnd w e sig b k a t c)
    (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) a.cpu.external c.cpu.external) :
    CopyContext w e i c := by
  have tables : Frame BootPT.area a.cpu.external c.cpu.external :=
    (scratchKeep fr).mono fun _ hp => ⟨Direct.Inputs.tables hp,.inr (.inr (.inl hp))⟩
  have layout : Frame Direct.UserMap.layoutArea a.cpu.external c.cpu.external := by
    apply fr.mono
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    refine ⟨.inr (.inr (.inl ?_)),?_⟩
    · unfold inData
      omega
    · unfold Scratch Window
      omega
  refine ⟨⟨s.ready,?_,fun p hp => s.backing p (ctx.ready.aperture p hp)⟩,
    ctx.resident.layout.frame layout,ctx.resident.tree.frame (tables.mono (UserState.pages_area i)),
    fun p hp => s.backing p (ctx.resident.backed p hp),s.ready.present⟩
  rw [s.kept.root]
  exact ctx.ready.root.frame s.kept.tables

theorem ResolveInputs.context (inputs : ResolveInputs w e i a) : CopyContext w e i a :=
  ⟨inputs.ready,inputs.layout,inputs.tree,inputs.back,inputs.ready.present⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem statFrame (fr : Frame statKeep m u) : Frame (fun p => Inputs p ∧ ¬ Scratch p) m u := by
  apply fr.mono
  rintro p ⟨inp,out⟩
  refine ⟨inp,?_⟩
  unfold Scratch Window at out
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem copiedFrame (fr : Frame copy32Keep m u) :
    Frame (fun p => Inputs p ∧ ¬ Scratch p) m u := by
  apply fr.mono
  rintro p ⟨inp,out⟩
  refine ⟨inp,?_⟩
  unfold Scratch Window at out
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StatCopy.transfer (inv : StatCopy rs m x) (mt : Matches x y) : StatCopy rs m y :=
  ⟨inv.1.transfer mt,inv.2.trans (mt.mem.mono fun _ hp => hp.1)⟩

theorem StatReturn.endAt (out : StatReturn (view h).regs m r y) (mt : Matches y (view c))
    (s : SegEnd w e sig b l h t c)
    (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram m)
    (nb : r ≠ KernelObjects.Dispatch.kBlock) :
    EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  have last : Frame Inputs m (view c).ram := out.ram ▸ mt.mem
  have total := fr.trans (last.mono fun _ hp => hp.1)
  refine ⟨EndAt.ofSeg s (mt.pc.trans out.pc) (by rw [mt.regs,out.sp]) (by rw [mt.regs,out.bx])
    (by rw [mt.regs,out.stride]) ?_,by rw [mt.regs,out.value]; exact nb⟩
  intro q hq
  rcases hq with body | record
  · exact scratchKeep total q body
  · exact scratchRecords total q record

structure StatAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (l : Nat) (h : PlatformState) (t : Nat) (c : PlatformState) : Prop where
  run : SegEnd w e sig b l h t c
  ctx : CopyContext w e i c
  mem : restricted w c.cpu.external
  inv : StatResolved (view h).regs (view h).ram (view c)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
