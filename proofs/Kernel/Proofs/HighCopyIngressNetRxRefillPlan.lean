import Kernel.Proofs.RunServiceDescriptor
import Kernel.Proofs.RunServiceSlot
import Kernel.Proofs.RunServiceStores
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.HighCopyIngressNetRxRefillFlags
import Kernel.Proofs.RunServiceRefill
import Kernel.Proofs.SlotModelJournalFrame
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NicBar (RxRing)
open Direct.RunService (SqWrite Reading Refill Held)
open Direct.SlotModel.NetRun.Rx (RefillCode RefillSite refillDescriptor)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {pkt : RxCompletion} {live : List RxCompletion} {h i j n : Nat} {o : StepObs}
  {pc : Addr} {op : Form} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem sqInput (p : Addr) (hp : RxRing p) : DmaRun.InputByte p := .inr (.inr (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem sqCtrl (p : Addr) (v : UInt8) (hp : SqWrite p v) :
    ¬ RunService.AqRegion p ∧ ¬ NicBar.ConfigBytes p :=
  ⟨RunService.sqWrite_away p v hp,RunService.input_config (sqInput p hp)⟩

theorem sqPolicy : Direct.HighCert.Policy e sig
    (HighCert.Trace RxRing SqWrite w e sig) RxRing (Reading e sig b h pkt live) :=
  RunService.Active.slot_policy (fun p _ hp => RunService.input_away (sqInput p hp)) sqCtrl
    fun p hp => .inl (sqInput p hp.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem sqOrigin (site : RefillSite pc op)
    (log : ∀ q, Avoids NicBar.Rx.Away (op.eval x q).write.journal) :
    HighCert.Origin RxRing SqWrite x pc op ∧ Direct.HighCert.PublicAt w RxRing x op := by
  rcases site.site with s | s
  · have orig : HighCert.Origin RxRing SqWrite x pc op := .direct s
    exact ⟨orig,(Direct.HighCert.Public.direct s.stable).atView orig.stable⟩
  · have orig : HighCert.Origin RxRing SqWrite x pc op :=
      .dma s fun q p v hit _ => Classical.byContradiction ((log q).2 p v hit)
    exact ⟨orig,(Direct.HighCert.Public.direct s.stable).atView orig.stable⟩

inductive RxSqSite (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {a c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form} :
      HighCert.Witness RxRing SqWrite w e sig i a c o x pc op → RefillSite pc op →
      (∀ q, Avoids NicBar.Rx.Away (op.eval x q).write.journal) → RxSqSite w e sig i a c o
  | enter {i : Nat} {a d c : PlatformState} {o r : StepObs} {op : Form} :
      RefillSite a.cpu.RIP op → KernelPause w e sig i a d c o r → RxSqSite w e sig i a d o
  | leave {i : Nat} {a d c : PlatformState} {o r : StepObs} {op : Form} :
      RefillSite a.cpu.RIP op → KernelPause w e sig i a d c o r → RxSqSite w e sig (i+1) d c r

structure RxSqTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  secure : HighCert.KernelSecure RxRing SqWrite w e sig i a c o
  frame : Frame Direct.Inputs a.cpu.external c.cpu.external
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  skip : a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc
  site : RxSqSite w e sig i a c o

def RxSqCursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (start : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i a => HighCert.Ready w e a ∧ KernelState a ∧ Kept start a ∧ DataKept start a ∧
    Reading e sig b h pkt live i a ∧ ∃ x, RefillCode n x Q ∧
      Direct.HighCert.Matches RxRing x (view a) ∧
      Frame (Resume.StableByte w) x.ram a.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem sqAway {p : Addr} (hp : Direct.Inputs p) : NicBar.Rx.Away p := by
  intro ring
  have dma := (NicBar.RxRing.dma ring).bounds
  rcases Direct.HighCert.Support.inputs (fun _ => False) hp with low | high
  · exact low.2 dma
  · omega

theorem sqNormal :
    Resume.Normal e sig (RxSqTick w e sig) (Resume.Eligible sig)
      (RxSqCursor w e sig b h pkt live a Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i u ⟨ready,state,prior,data,active,x,proof,mt,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site ip guard log cont =>
    have raised := ready.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) u) :=
      fun pending => blocked ⟨pending,raised.free,raised.run.movss⟩
    obtain ⟨origin,pub⟩ := sqOrigin (w := w) site log
    obtain ⟨c,o,step,post,_,kept,carry⟩ :=
      HighCert.ordinary ready state.segments clear origin ip mt guard
    obtain ⟨after,rel,frame⟩ := step.result sqPolicy active fr
    have safe : HighCert.Protects w SqWrite :=
      RunService.input_protects ready.world fun p _ => sqInput p
    have checked : HighCert.KernelSecure RxRing SqWrite w e sig i u c o := .issue step safe pub
    have atSite : u.cpu.RIP = pc := mt.pc.trans ip
    refine ⟨n,c,o,rfl,checked.kernel.edge,⟨checked,?_,atSite.symm ▸ site.other,
      atSite.symm ▸ site.skip,.issue step site log⟩,
      ⟨post,step.kernel state,prior.trans kept,data.trans step.data,after,_,
        cont (reading e sig op i u),rel,frame⟩,carry⟩
    obtain ⟨_,issued,svc⟩ := step.bus
    have eq := issued.ram
    rw [(raised_fields (sig i) u).2.2.2.2.1] at eq
    have hf := svc.frame
    rw [eq] at hf
    exact ((SysTransition.journalFrame _ (log (reading e sig op i u)).2).mono
      fun _ => sqAway).trans (hf.mono fun _ hp => (Inputs.stable ready.world hp).2)

theorem sqPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (RxSqTick w e sig) (Resume.Eligible sig)
      (RxSqCursor w e sig b h pkt live a Q) (fun n => n = 0) := by
  rintro n i u ⟨ready,state,prior,data,active,x,proof,mt,fr⟩ more go
  have current : inText u.cpu.RIP ∧ ∃ op, RefillSite u.cpu.RIP op := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc op site ip _ _ _ =>
      have atSite : u.cpu.RIP = pc := mt.pc.trans ip
      rw [atSite]
      exact ⟨site.site.elim (fun s => s.bytes.1) (fun s => s.bytes.1),op,site⟩
  obtain ⟨text,op,site⟩ := current
  obtain ⟨d,c,o,r,t⟩ := handler ready.toReady state.segments text go
  obtain ⟨post,kept,after,res⟩ := HighCert.KernelCode.resume t ready sqPolicy active
  have en : HighCert.KernelPauseStep w e sig i u d o :=
    ⟨.enter ready t.start (HighCert.phase t),.enter t⟩
  have lv : HighCert.KernelPauseStep w e sig (i+1) d c r :=
    ⟨.leave ready t.start (HighCert.phase t),.leave t⟩
  refine ⟨_,c,t.trip.detour ?_ ?_,⟨post,t.kernel state,prior.trans kept,data.trans t.data,after,
    x,proof,mt.trans res,fr.trans t.trip.restore.frame⟩,t.consumes⟩
  · exact ⟨.pause en,en.slot.stable.mono (fun _ => Inputs.stable ready.world),
      site.other,site.skip,.enter site t⟩
  · exact ⟨.pause lv,lv.slot.stable.mono (fun _ => Inputs.stable ready.world),
      by rw [t.trip.delivery.rip]; decide,by rw [t.trip.delivery.rip]; decide,.leave site t⟩

theorem sqFollow (proof : RefillCode n (view a) Q) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (active : Reading e sig b h pkt live i a) :
    Resume.PlanCost e sig (RxSqTick w e sig) n i a (fun j c =>
      Reading e sig b h pkt live j c ∧ HighCert.KernelResult RxRing w e a Q c) := by
  have start : RxSqCursor w e sig b h pkt live a Q n i a :=
    ⟨ready,state,.refl _,.refl _,active,_,proof,.refl _,.refl _⟩
  refine .segment (Inv := RxSqCursor w e sig b h pkt live a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start sqNormal (sqPauses handler)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,after,y,fin,rel,frame⟩
  cases fin with
  | done result => exact ⟨after,post,sc,kept,data,y,result,rel,frame⟩

structure RxSubmitted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  state : KernelState c
  kept : Kept a c
  data : DataKept a c
  refill : Refill e sig b h pkt live (Direct.NetRun.rxStored a.cpu.external (h+32) pkt.id) j c
  held : Frame (Held pkt) a.cpu.external c.cpu.external
  frame : Frame Direct.Inputs a.cpu.external c.cpu.external
  pc : c.cpu.RIP = 0x209878
  ecx : (view c).regs[1].setWidth 32 = RunService.counter (h+32)
  regs : KeepsRegs [1,6] (view a).regs (view c).regs

theorem rxDescriptorPlan (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (active : Reading e sig b h pkt live i a)
    (ip : a.cpu.RIP = 0x209834) (ptr : (view a).regs[13] = 0x1605000)
    (idx : (view a).regs[2] = NetRun.Rx.index (h+32)) (reg : (view a).regs[14] = bump pkt.id)
    (pool : (view a).regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + pkt.id * 2048))
    (tail : NicBar.Rx.tail a.cpu.external (h+32)) :
    Resume.PlanCost e sig (RxSqTick w e sig) 9 i a (RxSubmitted w e sig b h pkt live a) := by
  have cert := refillDescriptor (x := view a) ip ptr idx reg pool tail
  refine (sqFollow cert handler ready state active).history.weaken ?_
  rintro j c ⟨path,_,after,out⟩
  have trace := path.map (Q := HighCert.Trace RxRing SqWrite w e sig)
    fun _ _ _ _ _ s => s.secure.kernel.trace
  have frame := path.fold (fun _ z => Frame Direct.Inputs a.cpu.external z.cpu.external)
    (.refl _) (fun _ _ _ _ old _ s => old.trans s.frame)
  have held := (active.copy trace (fun p _ hp => RunService.input_away (sqInput p hp)) sqCtrl).2
  obtain ⟨rd,kd,kp,dk,z,result,mt,_⟩ := out
  have sq : Frame RxRing z.ram c.cpu.external :=
    mt.mem.mono fun _ hp => .inl ⟨.inr (.inr (.inl hp.dma)),fun _ => hp⟩
  rw [result.ram] at sq
  exact ⟨rd,kd,kp,dk,⟨after,sq⟩,held pkt List.mem_cons_self,frame,mt.pc.trans result.pc,
    by rw [mt.regs,result.ecx],by rw [mt.regs]; exact result.keep⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
