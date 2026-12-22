import Kernel.Proofs.HighCertKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def KernelResult (D : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (b : PlatformState) (Q : View → Prop) (c : PlatformState) : Prop :=
  Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
    ∃ y, Q y ∧ Matches D y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

inductive KernelCode (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (K : Check) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → KernelCode D J w e sig K 0 x Q
  | step {n x Q pc op} : Origin D J x pc op →
      (∀ {k a c o}, Witness D J w e sig k a c o x pc op → K k a c o) →
      x.pc = pc → op.guard x →
      (∀ sample, Journal J (op.eval x sample).write →
        KernelCode D J w e sig K n ((op.eval x sample).apply x) Q) →
      KernelCode D J w e sig K (n+1) x Q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {x : View} {pc : Addr} {op : Form}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}
variable {K : Check} {I : Resume.Post}

theorem KernelResult.result (h : KernelResult D w e b Q c) : Result D w e b Q c :=
  ⟨h.1,h.2.1.segments,h.2.2.1,h.2.2.2.2⟩

namespace KernelCode

def Checked (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (K : Check) : Check :=
  fun i b c o => KernelTrace D J w e sig i b c o ∧ K i b c o

def Cursor (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (K : Check)
    (start : PlatformState) (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => Ready w e b ∧ KernelState b ∧ Kept start b ∧ DataKept start b ∧ I i b ∧
    ∃ x, KernelCode D J w e sig K n x Q ∧ Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem normal (policy : Policy e sig (Trace D J w e sig) D I) :
    Resume.Normal e sig (Checked D J w e sig K) (Resume.Eligible sig)
      (Cursor D J w e sig K a I Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,state,prior,data,inv,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site check ip guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,_,kept,carry⟩ := ordinary h state.segments clear site ip hx guard
    obtain ⟨inv',rel,frame⟩ := step.result policy inv fr
    have trace : KernelTrace D J w e sig i b c o := .issue step
    exact ⟨n,c,o,rfl,trace.edge,⟨trace,check step⟩,
      ⟨post,step.kernel state,prior.trans kept,data.trans step.data,inv',_,
        cont (reading e sig op i b) step.recorded,rel,frame⟩,carry⟩

theorem resume (p : KernelPause w e sig i b d c o r) (h : Ready w e b)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b) :
    Ready w e c ∧ Kept b c ∧ I (i+2) c ∧ Matches D (view b) (view c) := by
  have en : Interruption w e sig i b d o := .enter h p.start (phase p)
  have lv : Interruption w e sig (i+1) d c r := .leave h p.start (phase p)
  obtain ⟨mid,first⟩ := policy inv en.trace
  obtain ⟨last,second⟩ := policy mid lv.trace
  obtain ⟨_,ret₁,pre₁⟩ := en.retired (D := D)
  obtain ⟨_,ret₂,pre₂⟩ := lv.retired (D := D)
  have held := (pre₁.trans (first ret₁)).trans (pre₂.trans (second ret₂))
  obtain ⟨post,keep,res⟩ := (phase p).resume h p.start
  exact ⟨post,keep,last,res.pc,res.regs,res.flags,
    Direct.HighCert.Support.frame h.world p.trip.restore.frame held⟩

theorem pauses (handler : KernelHandler w e sig) (policy : Policy e sig (Trace D J w e sig) D I)
    (check : ∀ {k a c o}, KernelPauseStep w e sig k a c o → K k a c o) :
    Resume.Pauses e sig (Checked D J w e sig K) (Resume.Eligible sig)
      (Cursor D J w e sig K a I Q) (fun n => n = 0) := by
  rintro n i b ⟨h,state,prior,data,inv,x,proof,hx,fr⟩ more go
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ hpc _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h.toReady state.segments ip go
  obtain ⟨post,kept,inv',res⟩ := resume p h policy inv
  have det := kernelDetour p h state.segments
  refine ⟨_,c,det.map ?_,⟨post,p.kernel state,prior.trans kept,data.trans p.data,
    inv',x,proof,hx.trans res,fr.trans p.trip.restore.frame⟩,p.consumes⟩
  exact fun _ _ _ _ _ pause => ⟨.pause pause,check pause⟩

theorem followKernel (proof : KernelCode D J w e sig K n x Q)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (check : ∀ {k a c o}, KernelPauseStep w e sig k a c o → K k a c o) :
    Resume.PlanCost e sig (Checked D J w e sig K) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) := by
  have start : Cursor D J w e sig K b I Q n i b :=
    ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := Cursor D J w e sig K b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal policy)
    (pauses handler policy check) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,state,kept,data,inv',y,fin,rel,frame⟩
  cases fin with
  | done result => exact ⟨inv',post,state,kept,data,y,result,rel,frame⟩

end KernelCode

theorem Guarded.kernelCode (proof : Guarded w D J n x Q) (safe : Protects w J) :
    KernelCode D J w e sig (Live.Tracked w e sig) n x Q := by
  induction proof with
  | done h => exact .done h
  | step site pub ip guard _ ih => exact .step site (fun step => step.live safe pub) ip guard ih

theorem Guarded.followKernel (proof : Guarded w D J n x Q)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Protects w J) (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b) :
    Resume.PlanCost e sig (KernelSecure D J w e sig) n i b
      (fun j c => I j c ∧ KernelResult D w e b Q c) :=
  ((proof.kernelCode safe).followKernel handler ready state same fr policy inv
    (fun p => p.slot.live)).map fun _ _ _ _ _ h => ⟨h.1,h.2⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
