import Kernel.Proofs.AssemblyVisitLseek
import Kernel.Proofs.HighCopyIngressNetRxSeed
import Kernel.Proofs.SlotModelCallMemory
import Kernel.Proofs.EgressRunRank

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {x y : View}

def CallCut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (a : PlatformState) : Prop :=
  ¬ Tx.nicOffline KernelLinkMap.pinned a → ∃ p h,
    Direct.EgressRun.Ranked e sig b p k a ∧ RunService.Resident e sig b h k a ∧
      DmaRun.Markers a.cpu.external ∧ NicBar.Backed a.cpu.external ∧ Direct.EgressRun.Registered a

structure Dispatch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) (i : Nat) (a : PlatformState) : Prop where
  path : Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) i a
  request : Transport.request FsRun.lm pin (traceWith e sig b) j i 34
  selected : SlotModel.Selected w e 0 a
  memory : CallMemory e sig b j i a
  route : ∃ k c, AtDispatchEntry w e sig b j 0 ip k c ∧ k+195 ≤ i ∧
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k c ∧
    Span e sig (History.Step w e sig) k c i a ∧ Kept c a ∧ DataKept c a ∧
    AuthorizedAt (traceWith e sig b) j 0 (view c) (view a) ∧
    ∃ y x, Fresh 0 (view c) y ∧ SysTransition.Handler y 34 0x200cae x ∧
      Permitted 0 y ∧ Matches x (view a)

theorem dispatchTyped (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34) :
    ∃ cost, (cost = 195 ∨ cost = 208) ∧
      Resume.PlanCost e sig (Prefix w e sig) cost (j+1) (traceWith e sig b (j+1))
        (Dispatch w e sig b j ip) := by
  have mem := call.call.callMemory ent.tr (UserRun.at_prefix ent.start) ent.src.user.cpu
  obtain ⟨cost,len,first⟩ := call.entryDriverChecked
  refine ⟨cost+195,by omega,?_⟩
  apply (first.history.map (Q := Prefix w e sig) fun _ _ _ _ _ s => .inl s).bind (m := 195)
  rintro k c ⟨before,_,atD⟩
  apply ((Driver.Framed.networkPrefix atD call.env svc (.inl nr)).map
    (Q := Prefix w e sig) fun _ _ _ _ _ s => .inr s).weaken
  rintro i a ⟨after,lo,sel,kp,dk,x,⟨y,fresh,hd,proc,ptr,size⟩,mt⟩
  have span := (before.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inl u).trans
    (after.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inr u)
  have steps := after.map (Q := RequestStep w e sig) fun _ _ _ _ _ s => s.1.1.1.request
  have data := (atD.memory mem).kernel (RequestStep.path steps)
    atD.selected.ready sel.ready (RequestStep.tables steps)
  have req := RequestStep.advance steps (atD.memory mem) (atD.request svc)
  have orig := atD.origin
  have args := fresh.authorizedAt orig hd proc ptr size mt
  have perm := (permitted_iff orig.roles orig.entered orig.runnable orig.current
    (orig.guards.trans fresh.guards)).mpr svc
  have eq : (regRax (traceWith e sig b j).cpu).toNat = 34 := by rw [nr]; rfl
  rw [eq] at hd req
  exact ⟨span,req,sel,data,k,c,atD,lo,
    before.map (fun _ _ _ _ _ s => .inl s.1.1),Driver.Framed.Step.path after,kp,dk,
    args,y,x,fresh,hd,perm,mt⟩

theorem dispatchPlan (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34) :
    PhysicalPlan VisitInvariant w e sig b (fun i a => Dispatch w e sig b j ip i a ∧
      AtCut VisitInvariant w e sig b j i a) (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨cost,len,path⟩ := dispatchTyped ent call svc nr
  have phys := ordinaryCallPlan ent (debugProtection ent.here.boot) path fun s => .inl s
  exact ⟨cost,by omega,phys.history.weaken fun h => ⟨h.2.2,ent.cut h.1⟩⟩

theorem Dispatch.service (d : Dispatch w e sig b j ip i a) : Tx.inServiceKernel pin a := by
  have live := d.request.2.2.2.2 i d.request.1 (Nat.le_refl _)
  rw [← d.memory.state]
  exact ⟨live.1,live.2.2.1⟩

theorem Dispatch.frame (d : Dispatch w e sig b j ip i a) :
    Frame (fun p => Direct.Inputs p ∧ OutsideCall 0 p)
      (traceWith e sig b j).cpu.external a.cpu.external := by
  obtain ⟨_,_,atD,_,_,_,_,_,_,_,_,fresh,hd,_,mt⟩ := d.route
  have ram := mt.mem
  rw [hd.mem] at ram
  exact ((atD.frame.mono fun _ hp => hp.1).trans
    (fresh.afterPush.frame.mono fun _ hp => hp.2)).trans (ram.mono fun _ hp => hp.1)

theorem Dispatch.layout (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0) : Direct.UserMap.LayoutWords a.cpu.external := by
  apply ent.src.resources.io.data.frame
  refine d.frame.mono ?_
  intro p hp
  unfold Direct.UserMap.layoutArea Window at hp
  refine ⟨(show Direct.FsRun.Records p from ⟨by omega,by omega⟩).input,?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem Dispatch.controller (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (cut : CallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned a) :
    ∃ p h, Direct.EgressRun.Ranked e sig b p i a ∧ RunService.Marked e sig b h i a ∧
      NicBar.Backed a.cpu.external ∧ Direct.EgressRun.Registered a := by
  have hb := ent.here.boot
  have cpu := rxPrefixGuarded b hb.1 d.path
  have dma : (traceWith e sig b (j+1)).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [ent.here.cfg]
    exact (entry hb).dma
  have down := RunService.GuardedCpu.offlineSpan cpu dma
  obtain ⟨p,h,rank,res,markers,bar,regs⟩ := cut fun off => up (down off)
  have mark : RunService.Marked e sig b h (j+1) (traceWith e sig b (j+1)) :=
    ⟨⟨res,rank.idle,rank.slot.tail,rank.slot.pending⟩,markers⟩
  have idle := (rank.toIdleRank.throughQuiet hb cpu res.receiver fun s =>
    ⟨s.priv,s.empty,s.cpu,s.register⟩).1
  have idx : Frame Direct.EgressRun.TxIndices (traceWith e sig b (j+1)).cpu.external
      a.cpu.external := by
    intro q hq
    have inp : Direct.Inputs q := Workspace.input (.inl (by
      unfold Direct.EgressRun.TxIndices Window at hq
      omega))
    refine (d.frame q ⟨inp,?_⟩).trans (call.call.frame q inp).symm
    unfold Direct.EgressRun.TxIndices Window at hq
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  exact ⟨p,h,⟨idle,rank.words.frame idx⟩,
    mark.through hb call.covered cpu (fun s => ⟨s.priv,s.empty,s.cpu,s.register⟩)
      (Prefix.counters d.path) down,
    cpu.fold (fun _ z => NicBar.Backed z.cpu.external) bar
      fun _ _ _ _ old edge tick => old.transfer (HighCert.replayPresent edge tick.log),
    regs.through cpu fun s => s.register⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
