import Kernel.Proofs.HighCopyIngressNetRxSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (rxStack rxArea rxFrame)
open Direct.SlotModel.SysTransition
open Direct.SlotModel.NetRun.Rx (again)
open Direct.RunService (phaseHit Counters Resident CounterBytes GuardedCpu)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.Schedule (OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {i j k l h s : Nat} {x y t : View} {ip r : Addr}

theorem RxProbe.resident (probe : RxProbe w e sig b h x i a l d)
    (counts : Counters x.ram h) : Resident e sig b h l d := by
  obtain ⟨_,_,_,_,_,_,_,_,active,path,_⟩ := probe.route
  have current := (active.through (path.map fun _ _ _ _ _ p =>
    p.guarded.cpu.preserves p.guarded.empty p.guarded.register)).1
  apply current.resident
  refine counts.frame (((rxFrame x rxArea).mono ?_).trans
    (probe.stackFrame.mono fun _ hp => RunService.counter_input hp))
  intro p hp
  change ¬ Window 0x123fed0 72 p
  unfold CounterBytes Window at hp
  unfold Window
  omega

theorem rxReplyResident {m : Ram} (hw : valid w) (old : Resident e sig b h k c)
    (path : Span e sig (RxLeaf w e sig) k c s f)
    (fr : Frame CounterBytes c.cpu.external m) (ram : t.ram = memStore m (raxCell 0) r)
    (mt : Matches t (view f)) : Resident e sig b h s f := by
  have safe : Span e sig (GuardedCpu w e sig) k c s f :=
    path.map fun _ _ _ _ _ step => (rxLeafProgress hw step).guarded
  refine old.through (safe.map fun _ _ _ _ _ p => p.cpu.preserves p.empty p.register)
    (Frame.trans (m' := t.ram) ?_ (mt.mem.mono fun _ hp => RunService.counter_input hp))
    (GuardedCpu.offlineSpan safe old.dma)
  rw [ram]
  apply fr.trans
  apply rxAfterRax
  intro p hp
  unfold CounterBytes Window at hp
  unfold OutsideTF Window
  rw [tf0]
  omega

def RxAfterTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (x : View) : Check :=
  fun k u v o => RxLeaf w e sig k u v o ∨
    ∃ pkt live, RxHitTick w e sig b j h pkt live x k u v o

def RxAfter (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (x : View) (l : Nat) (d : PlatformState) : Resume.Post :=
  fun s f => Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external ∧
    ∃ r, ScheduledAnswer w e (traceWith e sig b) j 0 r f ∧
    ((¬ phaseHit h ((view d).regs[1].setWidth 32) ∧ r = again ∧
      Resident e sig b h s f ∧ Span e sig (RxLeaf w e sig) l d s f ∧ l+29 ≤ s) ∨
    (phaseHit h ((view d).regs[1].setWidth 32) ∧ Resident e sig b (h+1) s f ∧
      ∃ pkt live k c, Span e sig (RxHitTick w e sig b j h pkt live x) l d k c ∧
        RxHitResult w e sig b j h pkt live x l d k c ∧ r = (view c).regs[0] ∧
        Span e sig (RxLeaf w e sig) k c s f ∧ k+22 ≤ s))

theorem rxAfterPlan (handler : KernelHandler w e sig)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j))
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (mt : Matches x (view a)) (data : DataKept c a)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu)
    (probe : RxProbe w e sig b h x i a l d) (counts : Counters x.ram h)
    (route : RxRouteState e sig b j l d) :
    ∃ n, Resume.PlanCost e sig (RxAfterTick w e sig b j h x) (n+22) l d
      (RxAfter w e sig b j h x l d) := by
  obtain ⟨net,saved,bx,stride⟩ := rxEntrySaved fresh hd perm
  let T := RxAfterTick w e sig b j h x
  have hw := probe.selected.ready.world
  have before := data.trans probe.data
  by_cases hit : phaseHit h ((view d).regs[1].setWidth 32)
  · obtain ⟨pkt,live,n,body⟩ :=
      rxHitPlan handler ent up atD fresh hd mt net dest size probe counts route hit
    refine ⟨38+n,(body.history.map (Q := T) fun _ _ _ _ _ step =>
      .inr ⟨pkt,live,step⟩).bind (m := 22) ?_⟩
    rintro u v ⟨path,_,fin⟩
    have selected := fin.selected probe path
    have reply := fin.replyLeaf handler probe.saved saved bx stride
    refine (reply.history.map (Q := T) fun _ _ _ _ _ step => .inl step).weaken ?_
    rintro s f ⟨_,len,tail,rd,kd,kp,dk,t,atS,ram,mf⟩
    have sel := rxReplySelected selected tail rd kd kp dk ram mf
    have res := rxReplyResident hw fin.resident tail (.refl _) ram mf
    obtain ⟨keep,answer⟩ := rxHitScheduled (c := v) atD fresh hd saved fin.frame sel
      (before.trans (fin.data.trans dk)) atS ram mf
    exact ⟨keep,_,answer,.inr ⟨hit,res,pkt,live,u,v,path,fin,rfl,tail,len⟩⟩
  · have reply := probe.missLeaf handler hit saved bx stride
    refine ⟨7,(reply.history.map (Q := T) fun _ _ _ _ _ step => .inl step).weaken ?_⟩
    rintro s f ⟨_,len,path,rd,kd,kp,dk,t,atS,ram,mf⟩
    have ordinary := path.map (Q := RxOrdinary w e sig) fun _ _ _ _ _ step => rxLeafOrdinary step
    have sel := probe.missSelected ordinary rd kd kp dk ram mf
    have keep := (rxMissFrames atD fresh hd ram mf).1
    have answer := rxMissScheduled atD saved sel (before.trans dk) atS ram mf keep
    have out := rxReplyResident hw (probe.resident counts) path
      (fun _ hp => (probe.stackFrame _ (RunService.counter_input hp)).symm) ram mf
    exact ⟨keep,again,answer,.inl ⟨hit,rfl,out,path,len⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
