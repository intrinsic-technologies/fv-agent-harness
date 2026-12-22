import Kernel.Proofs.RunGuardAnswerScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.AnswerReady
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons User)
open Assembly.Slice (CheckedTick PeerState PeerReply PeerFrame PeerImage)
open Schedule (Logged ChangeDetail Recorded)
open SlotModel (KernelChecked)
open SlotModel.Schedule (SameSlot OutsideScan PeerChanged ChangeBytes FreshStep
  FreshVisit VisitStep stateWord held_answer)
open SlotModel.SysTransition (FastSelection current_load restoredOwners poppedOwners OwnerBytes)
open ProcessRun (field field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l t : Nat} {i v : Fin 16} {r entry sp addr : Addr}
  {R : PlatformState → Prop} (p : AnswerReady w e sig b R i r k x)
include p

section
variable (h : SameSlot w e sig i 0x2070b2 l x y)
include h

theorem samePeers : PeerState i y ∧ SlotModel.FaultDispatch.Owner i y := by
  have keep := scanPeerFrame h.toScanFrame
  refine ⟨p.peers.transfer h.atRestore.owned ((keep i).mode.trans p.peers.mode)
      (p.peers.active.carry (keep i)) (fun v _ => keep v),h.selected.root,?_,?_⟩
  · apply UInt32.toBitVec_inj.mp
    rw [← current_load]
    exact h.atRestore.active.trans ((by decide +kernel : ∀ v : Fin 16,
      (SlotModel.SysTransition.slotNum v).setWidth 32 = v.val.toUInt32.toBitVec) i)
  · exact UInt32.toBitVec_inj.mp ((field_load y i (off := 688) (by decide)).symm.trans h.active)

theorem sameFast : FastSelection i 0x2070b2 (view y) ∧ PeerReply y.cpu.external i := by
  have reply := p.reply.frame (h.held i)
  exact ⟨⟨h.atRestore.pc,h.atRestore.saved.off,h.atRestore.saved.tf,h.atRestore.sp,
    h.outer,.inl rfl,reply.mode⟩,reply⟩

theorem sameCommons (hb : Booted pin w e b)
    (path : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y) :
    Commons w e sig b l y ∧ RunService.Registration e sig b l y ∧ UserRun.Conditions w sig l y := by
  obtain ⟨dev,reg⟩ := p.common.device.guarded hb p.covered
    (path.map fun _ _ _ _ _ step => .kernel hb.1 step.1.1 step.1.2.safe)
    (h.frame.mono fun _ hp => OutsideScan.driver hp) p.registered
  obtain ⟨owners,channels⟩ := p.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners :=
    ⟨p.seen,p.common.roles,channels⟩
  have mid := old.framed (P := Schedule.Recorded e sig (KernelChecked w e sig))
    p.actual p.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have fixM := ProcessDescriptors.Fixed.framed p.common.fixed p.seen (P := Schedule.Recorded e sig (KernelChecked w e sig))
    p.actual p.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have fr := path.fold (fun _ a => Frame Registry.fileBytes x.cpu.external a.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ step => prev.trans step.1.2.files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields p.common.files p.common.balanced
    p.common.ends fr h.ready.present
  have tables := UserRun.TableFrame.block (Logged.span path)
  refine ⟨⟨mid.roles,⟨owners,mid.channels⟩,files,bal,ends,p.common.tables.trans tables,
    h.selected.memory,dev,fixM⟩,reg,⟨h.ready.present,h.ready.precise⟩,⟨?_,?_,
      h.mxcsr p.conditions.mxcsr⟩,h.prior,tables.gdt p.conditions.gdt⟩
  · rw [h.kernel.ss]; rfl
  · rw [h.kernel.ss]; rfl

end

theorem freshPeers
    (ch : PeerChanged w e sig i v 0x2070b2 addr l x y) (ne : i ≠ v)
    (ctx : RoleLoader.Context x.cpu.external v entry sp)
    (out : FreshVisit w e sig v entry sp l y t z) :
    PeerState v z ∧ ∃ origin, SlotModel.SysTransition.AnswerWords i origin r z.cpu.external := by
  have visit := out
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,hit,_⟩ := visit
  have frame := (ch.held i).trans (freshFrame out (Ne.symm ne)).held
  obtain ⟨origin,words⟩ := p.words
  have owners := ((restoredOwners restore).trans (poppedOwners pop)).trans
    (hit.entered.frame.mono fun _ hp => hp.input)
  have fp : Inside OwnerBytes 0x20d1f8 4 :=
    ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,fun _ low high => .inr ⟨low,high⟩⟩
  have active := ctx.frame (ch.frame.mono fun _ hp => ChangeBytes.context (Ne.symm ne) hp)
  refine ⟨⟨(owners.load (n := 32) fp).trans ch.atRestore.owned,
    Registry.launch_reset restore pop hit.entered,
    (PeerImage.loaded active).frame (out.savedImageFrame v),?_⟩,origin,held_answer frame words⟩
  intro a other live
  have after := freshFrame out (Ne.symm other)
  by_cases same : a = i
  · subst a
    exact ⟨(p.peers.active.change ch).carry after,
      .saved (after.state.trans ((ch.state i).trans p.runnable)) (p.reply.frame frame)⟩
  have keep := (PeerFrame.change ch same).trans after
  obtain ⟨img,status⟩ := p.peers.peer a same (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

theorem freshArrival
    (hb : Booted pin w e b)
    (path : Span e sig (Logged e sig (ChangeDetail w e sig i)) k x l y)
    (ch : PeerChanged w e sig i v 0x2070b2 addr l x y)
    (run : stateWord x.cpu.external v = 1)
    (tail : Span e sig (Logged e sig (FreshStep w e sig)) l y t z)
    (out : FreshVisit w e sig v entry sp l y t z) :
    Here w e sig b t z ∧ User w e sig b t z v ∧ RunService.Registration e sig b t z := by
  obtain ⟨dev,reg⟩ := p.common.device.guarded hb p.covered
    (path.map fun _ _ _ _ _ step => .recordedChange hb.1 hb.2.1 step)
    (ch.frame.mono fun _ hp => ChangeBytes.driver i hp) p.registered
  have cov := (path.traced p.actual p.covered).1
  obtain ⟨device,registered⟩ := dev.fresh hb cov tail out reg
  have first := path.map (Q := Logged e sig (VisitStep w e sig i))
    fun _ _ _ _ _ step => ⟨⟨.inl step.1.1,step.1.2⟩,step.2⟩
  have history := first.trans (tail.map (Q := Logged e sig (VisitStep w e sig i))
    fun _ _ _ _ _ step => ⟨⟨.inr step.1.1,step.1.2⟩,step.2⟩)
  obtain ⟨owner,channels⟩ := p.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owner :=
    ⟨p.seen,p.common.roles,channels⟩
  have next := old.framed (P := Recorded e sig (VisitStep w e sig i))
    p.actual p.covered history (fun step => ⟨step.2.roles,step.2.files⟩)
  have fixN := ProcessDescriptors.Fixed.framed p.common.fixed p.seen (P := Recorded e sig (VisitStep w e sig i))
    p.actual p.covered history (fun step => ⟨step.2.roles,step.2.files⟩)
  have fr := path.fold (fun _ a => Frame Registry.fileBytes x.cpu.external a.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ step => prev.trans step.1.2.files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields p.common.files p.common.balanced
    p.common.ends fr ch.selected.ready.present
  have tables := path.fold (fun _ a => UserRun.TableFrame b a) p.common.tables
    fun _ _ _ _ prev _ step => prev.trans step.1.1.check.descriptors
  have finalTables := tail.fold (fun _ a => UserRun.TableFrame b a) tables
    fun _ _ _ _ prev _ step => prev.trans step.1.1.tables
  have cpu := out.atUser (Logged.mxcsr tail ch.mxcsr) (tables.gdt (UserInstr.placeholder_boot hb))
  have live : field y v lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((field_load y v (off := 688) (by decide)).symm.trans
      ((ch.state v).trans run))
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,hit,_⟩ := out
  have user := FsRun.iret_user files bal ends ch.atRestore.active live restore pop hit.entered
    cpu next.roles next.channels finalTables device fixN
  have full := p.edges.trans (history.map (Q := RunEdge w e sig)
    fun _ _ _ _ _ step => (VisitStep.loggedTick step b).step)
  have cur := user.cpu.sinceBoot hb full
  exact ⟨⟨hb,cur.covered,cur.atIndex,⟨cur.inv.1,.stop (.user user)⟩,cur.intact,cur.cfg⟩,
    user,registered⟩

end Kernel.Proofs.Direct.RunGuardCold.AnswerReady
