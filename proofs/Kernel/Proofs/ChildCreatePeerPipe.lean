import Kernel.Proofs.ChildCreatePeerMake
import Kernel.Proofs.ProcessSwitchOpen

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open ProcessSwitch RunGuardCold.Fresh
open NetRun.DenialVisit (Leaf PhysicalEntry LiveQueueVisits)
open SlotModel.VisitDescriptor (routedDesc)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (leafHistoryF)
open SlotModel.Schedule (stateWord)
open FsRun (TableBytes)

private theorem pipeAnswer {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n last : Nat} {i q : Fin 16} {ip : Addr}
    (original : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : SlotModel.SysTransition.IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 27)
    (lt : j < last) (user : (traceWith e sig b last).cpu.CPL = 3)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) q) :
    ∃ m d, j < m ∧ m ≤ last ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  have entry := handlerEntry original
  have src := entry.src
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨_,plan1⟩ := VisitRead.entryPlan (cost := 183) entry call
    fun o => routedDesc o (.inl nr)
  obtain ⟨l,h,lo,hi,span1,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩ :=
    byUser plan1 (fun s => s.priv) rfl entry.here.covered lt user
  have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
    rw [nr] at hd0
    exact hd0
  have cut := entry.cut span1
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have bootAH : Frame BootPT.area a.cpu.external h.cpu.external :=
    frAH.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e i a h x := by
    refine ⟨hw,he,rd,kc,ioH,dmaH,ent.selected.image,bootAH,?_,
      hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    · have wd := hd.word
      rw [sp] at wd
      exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have pipeJ (r : Nat) (small : r < 4) :
      ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) =
        ramReadU32 (traceWith e sig b j).cpu.external (Transport.pipeAddr FsRun.lm r) := by
    have area := FsRun.TableBytes.pipe ⟨r,by omega⟩
    exact LoaderSpan.word32 ent.frame _
      (fun t ht => FsRun.Records.input (FsRun.TableBytes.records (area.byte t (by omega))))
  have hU : ∀ r, Pipe2Used e sig b j r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r := by
    intro r hr
    unfold SlotModel.FsRecovery.Close.UsedAt
    rw [pipeJ r.val r.isLt]
    exact hr
  have hU' : ∀ r (small : r < 4), ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) = 1 →
      Pipe2Used e sig b j ⟨r,small⟩ := by
    intro r small hr
    unfold Pipe2Used SlotModel.FsRecovery.Close.UsedAt
    rw [← pipeJ r small]
    exact hr
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external := FsRun.TableBytes.channels tabA
  have choice : SlotModel.FsRecovery.Close.UsedAt a.cpu.external = Pipe2Used e sig b j :=
    funext fun r => propext ⟨hU' r.val r.isLt,hU r⟩
  obtain ⟨mb,planb⟩ := ChildAlloc.fullPlan (b := b) (l := l) (sig := sig) ctx tabA
  rw [choice] at planb
  obtain ⟨t,c,mid,upper,body,atC,dW⟩ := byUser planb
    (fun s => (s.1.1.1.wide.lite hw).2.2.2.priv) atH cut.covered hi user
  have d := DescriptorPhysical.doneOrig dW
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external c.cpu.external ∨
      SlotModel.FsRun.Pipe2.Made i a.cpu.external c.cpu.external := by
    rcases d.tab with same | made
    · exact .inl (sameAH.trans same)
    · exact .inr (made.back tabA)
  have path2 : Span e sig (Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans
      (body.map fun _ _ _ _ _ s => s.1.1.1)
  have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
  have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
    (pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab nr)
  have chk := (original.log.user original.src.user.cpu.ready.slot.user.cpl).1
  have ans := DescriptorPhysical.answerPhysF (cost := 1) he original.here original.src chk call rp
    (by omega) (Pipe2Rax.notBlock d.rax)
  obtain ⟨u,z,lower,bound,tail,_,⟨pick,res⟩,_,fr,_⟩ :=
    byUser ans (fun s => (Leaf.checked (b := b) hw s).2.priv)
      atC (body.traced atH cut.covered).1 upper user
  have files : Frame Registry.fileBytes c.cpu.external z.cpu.external :=
    tail.fold (fun _ state => Frame Registry.fileBytes c.cpu.external state.cpu.external)
      (.refl _) fun _ _ _ _ prev _ s =>
        prev.trans ((leafHistoryF s).1.frame.mono kept_files)
  have before : Frame TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have held : Exclusive h q := old.tables (before.trans tabA)
  have row : Frame (ChildAlloc.FullRow q) h.cpu.external c.cpu.external :=
    body.fold (fun _ v => Frame (ChildAlloc.FullRow q) h.cpu.external v.cpu.external)
      (.refl _) fun _ _ _ _ prev _ s => prev.trans (s.1.2 q held.allocated)
  have post : Exclusive c q := held.pipeBody rth.balanced (d.files rth).balanced d.tab row
  have state := (workerGuard (FreshKeepW.guards fr)).trans run
  exact ⟨u,z,by omega,bound,approachAnswer (pick.ready (by decide) res),state,
    (PreservedTables.files (x := c) (y := z) files).2 q post⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)

theorem Exclusive.pipeVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 27)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  rw [pre] at run old nr
  obtain ⟨_,_,lo,hi,step,state,held⟩ := pipeAnswer ent issued
    (BitVec.eq_of_toNat_eq nr) lt stop run old
  exact Exclusive.throughApproach keep step state lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate
