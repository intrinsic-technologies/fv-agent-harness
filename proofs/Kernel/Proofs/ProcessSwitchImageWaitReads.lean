import Kernel.Proofs.ProcessSwitchImageWait
import Kernel.Proofs.ProcessSwitchPoll
import Kernel.Proofs.ProcessSwitchWaitRow
import Kernel.Proofs.ProcessForkReply
import Kernel.Proofs.ProcessPipeCallFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.WaitImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh (HistKept FreshKeep)
open SlotModel.Schedule (ParkedBytes HeldBytes stateWord)
open SlotModel.ProcessRun.Orphan (frame_live)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.Borrow.Poll (pollJ PollExit Stage)
open SlotModel.UserCopy.Bulk (slotStores)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d h : PlatformState} {i v : Fin 16} {j k l t n : Nat} {ip : Addr} {o : StepObs}
  {x y : View} {J : Addr → UInt8 → Prop} {C : Prop}

def Peers (i : Fin 16) (a c : PlatformState) : Prop :=
  ∀ v, v ≠ i → Transport.live ProcessRun.lm c v →
    Frame (HeldBytes v) a.cpu.external c.cpu.external ∧
    Frame (UserState.Reads v) a.cpu.external c.cpu.external ∧
    Frame (FxState.Save.region v) a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Peers.trans (left : Peers i a c) (right : Peers i c d) : Peers i a d := by
  intro v ne live
  obtain ⟨words,mem,fx⟩ := right v ne live
  have same : stateWord d.cpu.external v = stateWord c.cpu.external v :=
    (words.mono (Q := ParkedBytes v) fun _ hp => HeldBytes.ofParked hp).load
      (n := 32) (ParkedBytes.state v)
  have prior := (frame_live (c := d) (.refl _) v).mp live
  change stateWord d.cpu.external v = 1 ∨ stateWord d.cpu.external v = 2 at prior
  rw [same] at prior
  obtain ⟨old,reads,first⟩ := left v ne ((frame_live (c := c) (.refl _) v).mpr prior)
  exact ⟨old.trans words,reads.trans mem,first.trans fx⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ofFrames (fr : Frames i a c)
    (fx : ∀ v, Frame (FxState.Save.region v) a.cpu.external c.cpu.external) : Peers i a c :=
  fun v ne _ => ⟨fr.peer v ne,fr.reads v,fx v⟩

theorem dispatch {nr : Nat} (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h)) :
    Peers i (traceWith e sig b j) h := by
  have hw := entry.here.boot.1
  have fr : Frame (FreshKeep i) a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have full : Frame (FreshKeep i) (traceWith e sig b j).cpu.external h.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans fr
  intro v ne _
  exact ⟨FreshKeep.held full ne,(entry.log.peerReads ne).trans
    ((ProcessFiles.pidReads call.env hw pre v).trans
      (SlotModel.ProcessRun.fork_low_reads call.env hw
        (hist.map fun _ _ _ _ _ s => s.1.kernel) (FreshKeep.tables fr) v)),FreshKeep.fx full v⟩

theorem reply (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (post : RunGuardCold.Fresh.VisitWait.ReplyPost w e sig i k c l d) : Peers i c d := by
  obtain ⟨path,_,_,_,_,_,_,_,tram,mt⟩ := post
  have keep := RunGuardCold.Fresh.VisitWrite.replyKeep tram mt
  exact fun v ne _ => ⟨FreshKeep.held keep ne,ProcessPipeCall.replyReads he hw path tram mt v,
    FreshKeep.fx keep v⟩

private def Outside (v : Fin 16) (J : Addr → UInt8 → Prop) : Prop :=
  ∀ p, (c6iMetalLayout.slotRange v).contains p → ∀ u, ¬ J p u

omit [Kernel.Proofs.NetworkConfig] in
private theorem slotOutside (ne : v ≠ i) : Outside v (slotStores true i) := by
  rintro p slot u ⟨_,own⟩
  have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint v i ne
  unfold PhysRange.disjoint at dis
  unfold PhysRange.contains at slot own
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem recorded {write : Write} (log : SlotModel.HighCert.Journal J write)
    (hw : valid w) (avoid : Outside v J) (m : Ram) :
    Frame (c6iMetalLayout.slotRange v).contains m (write.ram m) := by
  cases write with
  | none => exact .refl _
  | @store n addr value =>
    intro p hp
    apply memStore_getElem?_of_ne
    intro u hu eq
    exact avoid p hp (storedByte value u) (log p _
      ((BusMemory.entry_iff addr p value _).mpr ⟨u,hu,eq,rfl⟩)
      (SlotModel.NanoTime.slot_outside hw v p hp).2)

private theorem codeSlot (hw : valid w) (avoid : Outside v J)
    (step : SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig k a c o) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  intro p hp
  have out := SlotModel.NanoTime.slot_outside hw v p hp
  cases step with
  | issue hit _ =>
    obtain ⟨_,issued,svc⟩ := hit.bus
    have fr := svc.frame
    rw [issued.ram,(raised_fields (sig k) a).2.2.2.2.1] at fr
    exact (fr p out.1.2).trans (recorded issued.recorded hw avoid _ p hp)
  | pause irq => exact SlotModel.HighCert.trapFrame irq p out.1

private theorem pollSlot (hw : valid w) (ne : v ≠ i)
    (hit : SlotModel.SysTransition.PollEdgeX (pollJ i) w e sig k a c o) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  have outside : Outside v (pollJ i) := by
    rintro p hp u (ws | copy)
    · exact (SlotModel.NanoTime.slot_outside hw v p hp).2 ws
    exact slotOutside ne p hp u copy
  rcases hit with code | code | ⟨phase,_⟩
  · exact codeSlot hw outside code.control.1
  · exact codeSlot hw outside code.control.1
  have stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
    rcases phase with pause | ⟨_,test⟩
    · exact SlotModel.HighCert.trapFrame pause
    exact test.frame
  exact (UserImage.reads_frame hw stable v).mono fun _ hp => .inl hp

omit [Kernel.Proofs.NetworkConfig] in
private theorem throughBody {P : Check} (path : Span e sig P k a l c)
    (kept : Frame (HeldBytes v) a.cpu.external c.cpu.external)
    (step : ∀ {t x y o}, P t x y o →
      Frame (c6iMetalLayout.slotRange v).contains x.cpu.external y.cpu.external ∧
      UserRun.TableFrame x y) :
    Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  rintro p (slot | page | desc)
  · exact path.fold (fun _ z => peek z.cpu.external p = peek a.cpu.external p)
      rfl fun _ _ _ _ prev _ hit => ((step hit).1 p slot).trans prev
  · exact kept p (.inl page.1)
  exact path.fold (fun _ z => peek z.cpu.external p = peek a.cpu.external p)
    rfl fun _ _ _ _ prev _ hit => ((step hit).2.fields p desc).trans prev

theorem waitBody (hw : valid w)
    (path : Span e sig (RunGuardCold.Fresh.VisitWait.BodyTick w e sig b C i) l h t c)
    (post : RunGuardCold.Fresh.VisitWait.BodyPost w e i h t c) : Peers i h c := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,rel,stable⟩ := post.1.2
  have stack : FamilyWait4.Stack 0x123ff18 := .inl rfl
  have fr := SlotModel.SysTransition.waitActual hw stack done sh stable
  have states := SlotModel.SysTransition.waitState hw stack done sh rel
  intro v ne live
  have old := SlotModel.SysTransition.waitPrior states v live
  have peer := SlotModel.SysTransition.waitPeer stack fr old
  exact ⟨peer.held,throughBody path peer.held (fun hit =>
    ⟨codeSlot hw (slotOutside ne) hit.raw.control.1,hit.raw.control.1.descriptors⟩),peer.image⟩

theorem pollBody (hw : valid w) (kc : SlotModel.KernelState h)
    (path : Span e sig (SlotModel.SysTransition.PollTickX w e sig b (pollJ i)) l h t c)
    (post : Stage w e h (PollExit i 0x123ff18 0x200cae (HighCert.mask w (view h))) t c) :
    Peers i h c := by
  have fr := (RunGuardCold.Fresh.freshEnd hw kc
    (path.map fun _ _ _ _ _ hit => hit.drop) post).2
  have stack : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  intro v ne _
  have peer := SlotModel.Borrow.Poll.pollPeer stack fr v
  exact ⟨peer.held,throughBody path peer.held (fun hit =>
    ⟨pollSlot hw ne hit.2,hit.2.drop.descriptors⟩),peer.image⟩

end Kernel.Proofs.Direct.ProcessSwitch.WaitImage
