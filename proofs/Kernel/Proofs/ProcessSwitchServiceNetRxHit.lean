import Kernel.Proofs.ProcessSwitchServiceNetJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (NetCall)
open Direct.SlotModel.SysTransition (AtDispatchEntry Fresh)
open Direct.SlotModel.StackOnly.HighCert (rxCount_nat)
open Direct.RunService (phaseHit Counters)
open Direct.RunGuardCold.Cost (bindVariable)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.IngressFilter (callCost)
open ProcessSwitch.ServiceNet (kernelSlot secureByte barSlot address)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 820000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l h : Nat} {x y : View} {ip p : Addr}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray} {o : StepObs}

abbrev RxKeepByte (p : Addr) (T : Check) : Check := fun t u v obs =>
  T t u v obs ∧ peek v.cpu.external p = peek u.cpu.external p

theorem probeByte (hw : valid w) (reg : (c6iMetalLayout.slotRange 0).contains p)
    (step : RxProbeTick w e sig b k a c o) :
    peek c.cpu.external p = peek a.cpu.external p := by
  rcases step with leaf | load
  · exact kernelSlot hw leaf.1.1.kernel 0 p reg
  exact load.stable p (NanoTime.slot_outside hw 0 p reg).1

theorem decisionByte (hw : valid w) (reg : (c6iMetalLayout.slotRange 0).contains p)
    (step : RxDecisionTick w e sig b i d h pkt live f k a c o) :
    peek c.cpu.external p = peek a.cpu.external p := by
  rcases step with filter | leaf
  · exact filter.stable p (NanoTime.slot_outside hw 0 p reg).1
  exact kernelSlot hw leaf.1.1.kernel 0 p reg

theorem finishByte {m : Ram} {va cap : Addr} (hw : valid w)
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (out : ¬ ProcessView.Buffer (traceWith e sig b j) 0 va.toNat cap.toNat p)
    (tree : UserState.Tree m 0) (pages : Frame BootPT.area (traceWith e sig b j).cpu.external m)
    (step : RxFinishTick w e sig b j h pkt live va cap m k a c o) :
    peek c.cpu.external p = peek a.cpu.external p := by
  rcases step with (leaf | copy) | ((leaf | sq) | bell)
  · exact kernelSlot hw leaf.1.1.kernel 0 p reg
  · apply secureByte hw copy.secure.1 reg
    rintro _ ⟨off,bound,hit,_⟩
    rw [rxCount_nat] at bound
    exact out ⟨off,Nat.lt_of_lt_of_le bound (Nat.min_le_right _ _),address tree pages hit⟩
  · exact kernelSlot hw leaf.1.1.kernel 0 p reg
  · apply secureByte hw sq.secure reg
    intro v write
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at write
    have := UserState.slot_high reg
    omega
  exact barSlot hw bell.kernel 0 p reg

theorem rxHitBytes (handler : KernelHandler w e sig)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j))
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (mt : Matches x (view a)) (net : NetCall x)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu)
    (probe : RxProbe w e sig b h x i a l d) (counts : Counters x.ram h)
    (route : RxRouteState e sig b j l d)
    (hit : phaseHit h ((view d).regs[1].setWidth 32))
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (out : ¬ ProcessView.Buffer (traceWith e sig b j) 0 x.regs[6].toNat x.regs[2].toNat p) :
    ∃ pkt live n, Resume.PlanCost e sig (RxKeepByte p (RxHitTick w e sig b j h pkt live x)) (38+n) l d
      (RxHitResult w e sig b j h pkt live x l d) := by
  obtain ⟨pkt,live,first⟩ := probe.reachFilter handler net counts hit
  let T := RxKeepByte p (RxHitTick w e sig b j h pkt live x)
  let R := RxHitResult w e sig b j h pkt live x l d
  have hw := probe.selected.ready.world
  refine ⟨pkt,live,bindVariable (S := R) (first.history.map (Q := T)
    fun _ _ _ _ _ s => ⟨.inl s,probeByte hw reg s⟩) ?_⟩
  rintro r g ⟨prefixSpan,lo,atF⟩
  have before := route.through hw prefixSpan (fun _ _ _ _ s => RxProbeTick.progress s hw)
  have config := atF.installed ent up atD fresh hd mt
  obtain ⟨f,len,payload,_⟩ := (Direct.HighCopy.packet_at atF.reading).data
  have middle := atF.decidePlan handler config before.ring before.covered payload len
  suffices ∃ n, Resume.PlanCost e sig T ((callCost f.size+3)+n) r g R by
    obtain ⟨n,path⟩ := this
    exact ⟨_,path⟩
  refine bindVariable (middle.history.map (Q := T)
    fun _ _ _ _ _ s => ⟨.inr (.inl ⟨r,g,f,s⟩),decisionByte hw reg s⟩) ?_
  rintro t v ⟨filterSpan,elapsed,atM⟩
  have after := before.through hw filterSpan (fun _ _ _ _ s => RxDecisionTick.progress s hw)
  have pre : Frame BootPT.area (traceWith e sig b j).cpu.external x.ram := by
    refine (rxKeepEntry atD fresh hd).mono ?_
    intro q hq
    refine ⟨Direct.Inputs.tables hq,?_,rxApart.tables q hq⟩
    unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
    rw [tf0]
    unfold BootPT.area at hq
    omega
  have pages : Frame BootPT.area (traceWith e sig b j).cpu.external v.cpu.external := by
    refine pre.trans (rxAcrossCalls atM.frame ?_)
    intro q hq
    refine ⟨Direct.Inputs.tables hq,?_⟩
    unfold BootPT.area at hq
    unfold Window
    omega
  have pt : Frame BootPT.area d.cpu.external v.cpu.external := by
    intro q hq
    have input := Direct.Inputs.tables hq
    refine (atM.frame q ⟨input,?_⟩).trans (probe.stackFrame q input).symm
    unfold BootPT.area at hq
    unfold Window
    omega
  have tree := (atM.ready.toReady.image probe.selected.image pt).slots 0
  obtain ⟨q,z,ret,test,mz,n,last⟩ :=
    atM.finish handler probe after counts (rxEntryLayout ent atD fresh hd) dest size
  refine ⟨n+20,(last.history.map (Q := T)
    fun _ _ _ _ _ s => ⟨.inr (.inr ⟨v.cpu.external,s⟩),finishByte hw reg out tree pages s⟩).weaken ?_⟩
  rintro s u ⟨finishSpan,bound,done⟩
  exact ⟨done.ready,done.kernel,atM.kept.trans done.kept,atM.data.trans done.data,
    done.resident,done.counts,(atM.frame.mono fun _ => rxCallBody).trans done.frame,
    done.pc,done.sp,done.nonblock,r,g,f,t,v,q,z,prefixSpan,lo,atF,payload,len,filterSpan,
    elapsed,atM,ret,test,mz,finishSpan,by omega,done⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
