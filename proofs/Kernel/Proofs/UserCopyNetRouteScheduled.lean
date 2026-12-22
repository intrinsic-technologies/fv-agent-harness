import Kernel.Proofs.UserCopyNetRouteShadow
import Kernel.Proofs.HighCopyIngressNetRxRouteScheduled
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.HighCert (Policy Protects)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Trace highPause)
open Kernel.Proofs.Direct.SlotModel.HighCert (KernelResult)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b : PlatformState} {x : View} {B : Prop}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {A Q : View → Prop} {I : Resume.Post}

def Marked (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (a : PlatformState) (I : Resume.Post)
    (A : View → Prop) : Check :=
  fun i b c o => StackOnly.HighCert.Secure D J w e sig i b c o ∧ RunControl b ∧
    (CopyRoute.entry b.cpu.RIP = true → I i b ∧ KernelResult D w e a A b) ∧
    Registry.PC.skip b ∧ c.cpu.MXCSR = b.cpu.MXCSR

theorem Marked.original {c : PlatformState} {o : StepObs}
    (h : Marked D J w e sig a I A i b c o) :
    RxRoute.HighCert.Marked D J w e sig a I A i b c o := by
  refine ⟨⟨h.1,h.2.1,fun eq => h.2.2.1 ?_⟩,h.2.2.2⟩
  exact (congrArg CopyRoute.entry eq).trans rfl

namespace Checked

def Cursor (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (a : PlatformState) (I : Resume.Post) (A Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n i b => SlotModel.HighCert.Ready w e b ∧ KernelState b ∧ Kept a b ∧ DataKept a b ∧
    I i b ∧ ∃ x B, Checked w D J B n x Q ∧ (B → A x) ∧
      Direct.HighCert.Matches D x (view b) ∧ Frame (Resume.StableByte w) x.ram b.cpu.external

theorem Cursor.entry (cur : Cursor D J w e a I A Q n i b) (more : n ≠ 0)
    (eq : CopyRoute.entry b.cpu.RIP = true) : I i b ∧ KernelResult D w e a A b := by
  obtain ⟨ready,state,kept,data,inv,x,B,path,onEntry,same,fr⟩ := cur
  refine ⟨inv,ready,state,kept,data,x,onEntry ?_,same,fr⟩
  cases path with
  | done => exact (more rfl).elim
  | step cut _ _ ip _ _ _ =>
    apply cut.entry
    exact (congrArg CopyRoute.entry (same.pc.trans ip)).symm.trans eq

theorem Cursor.skip (cur : Cursor D J w e a I A Q n i b) (more : n ≠ 0)
    (call : ∀ v, A v → v.pc ≠ KernelLinkMap.pinned.execCloexecPc) : Registry.PC.skip b := by
  obtain ⟨_,_,_,_,_,x,B,path,onEntry,same,_⟩ := cur
  intro eq
  cases path with
  | done => exact (more rfl).elim
  | step stamp _ _ ip _ _ _ =>
    have hit := same.pc.symm.trans eq
    exact call x (onEntry (stamp.close (ip.symm.trans hit))) hit

theorem normal (call : ∀ v, A v → v.pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (safe : Protects w J) (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I) :
    Resume.Normal e sig (Marked D J w e sig a I A) (Resume.Eligible sig) (Cursor D J w e a I A Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  intro n i b cur more blocked
  have skip := cur.skip more call
  have visit := cur.entry more
  obtain ⟨h,state,prior,data,inv,x,B,proof,_,hx,fr⟩ := cur
  cases proof with
  | done => exact (more rfl).elim
  | @step _ n x _ pc op stamp site pub ip guard recorded cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,_,kept,carry⟩ :=
      SlotModel.HighCert.ordinary h state.segments clear site ip hx guard
    obtain ⟨inv',rel,frame⟩ := step.result policy inv fr
    have trace : Trace D J w e sig i b c o := .issue step recorded
    obtain ⟨_,issue,svc⟩ := step.bus
    have fixed := issue.fixed svc
    have atSite : b.cpu.RIP = pc := hx.pc.trans ip
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ site.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,trace.trace.edge,
      ⟨⟨trace,step.live safe pub⟩,control,visit,skip,step.mxcsrOf stamp.mx⟩,
      ⟨post,(state.raise _).fixed fixed,prior.trans kept,(data.trans (.raise _ _)).trans (.fixed fixed),
        inv',_,False,cont (reading e sig op i b),False.elim,rel,frame⟩,carry⟩

theorem pauses (call : ∀ v, A v → v.pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (handler : KernelHandler w e sig)
    (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I) :
    Resume.Pauses e sig (Marked D J w e sig a I A) (Resume.Eligible sig) (Cursor D J w e a I A Q)
      (fun n => n = 0) := by
  intro n i b cur more go
  have skip := cur.skip more call
  have visit := cur.entry more
  obtain ⟨h,state,prior,data,inv,x,B,proof,onEntry,hx,fr⟩ := cur
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ _ pc _ _ site _ hpc _ _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h.toReady state.segments ip go
  have en : Trace D J w e sig i b d o := .enter h p
  have lv : Trace D J w e sig (i+1) d c r := .leave h p
  obtain ⟨mid,first⟩ := policy inv en.trace
  obtain ⟨last,second⟩ := policy mid lv.trace
  let trip := highPause p
  have entry : SlotModel.HighCert.Interruption w e sig i b d o := .enter h p.start trip
  have exit : SlotModel.HighCert.Interruption w e sig (i+1) d c r := .leave h p.start trip
  obtain ⟨_,ret₁,pre₁⟩ := entry.retired (D := D)
  obtain ⟨_,ret₂,pre₂⟩ := exit.retired (D := D)
  have held := (pre₁.trans (first ret₁)).trans (pre₂.trans (second ret₂))
  obtain ⟨ready,kept,resumed⟩ := trip.resume h p.start
  have frame := p.trip.restore.frame
  have same : Direct.HighCert.Matches D (view b) (view c) :=
    ⟨resumed.pc,resumed.regs,resumed.flags,Direct.HighCert.Support.frame h.world frame held⟩
  have away : CopyRoute.entry d.cpu.RIP ≠ true := by rw [p.trip.delivery.rip]; decide
  have enterControl : RunControl b := ⟨fun _ => ip,h.masked⟩
  have leaveControl : RunControl d := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [p.trip.delivery.rip]
      exact ⟨by decide,by decide⟩
    · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
      exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  have leaveSkip : Registry.PC.skip d := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  exact ⟨_,c,p.trip.detour
      ⟨⟨en,p.enter⟩,enterControl,visit,skip,(KernelInterruption.enter p).mxcsr⟩
      ⟨⟨lv,p.leave⟩,leaveControl,(fun eq => (away eq).elim),leaveSkip,
        (KernelInterruption.leave p).mxcsr⟩,
    ⟨ready,p.kernel state,prior.trans kept,data.trans p.data,last,x,B,proof,onEntry,
      hx.trans same,fr.trans frame⟩,p.consumes⟩

theorem follow (proof : Checked w D J B n x Q) (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e b) (state : KernelState b)
    (prior : Kept a b) (data : DataKept a b) (onEntry : B → A x)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Protects w J) (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I)
    (inv : I i b) (call : ∀ v, A v → v.pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Resume.PlanCost e sig (Marked D J w e sig a I A) n i b
      (fun j c => I j c ∧ KernelResult D w e a Q c) := by
  have start : Cursor D J w e a I A Q n i b :=
    ⟨ready,state,prior,data,inv,x,B,proof,onEntry,same,fr⟩
  refine .segment (Inv := Cursor D J w e a I A Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal call safe policy)
    (pauses call handler policy) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,dat,inv',y,_,fin,_,rel,frame⟩
  cases fin with
  | done result => exact ⟨inv',post,sc,kept,dat,y,result,rel,frame⟩

end Checked

end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert
