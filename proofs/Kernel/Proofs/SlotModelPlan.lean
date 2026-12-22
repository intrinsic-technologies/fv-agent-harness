import Kernel.Proofs.SlotModelContext
import Kernel.Proofs.SlotModelPick
import Kernel.Proofs.LiveSamplePlan
import Kernel.Proofs.RunEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}

structure Pause (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop where
  trip : Resume.RoundTrip w e sig i b d c o r
  enter : Live.Tracked w e sig i b d o
  leave : Live.Tracked w e sig (i+1) d c r
  ready : Ready w e c
  segments : Segments c
  mx : c.cpu.FXSAVE_MXCSR_Mask = b.cpu.FXSAVE_MXCSR_Mask
  consumes : Resume.Consumes sig i b (i+2) c

def Handler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Prop :=
  ∀ {k a}, Ready w e a → Segments a → inText a.cpu.RIP → Resume.Eligible sig k a →
    ∃ d c o r, Pause w e sig k a d c o r

inductive Interruption (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | enter {k a d c o r} : Pause w e sig k a d c o r → Interruption w e sig k a d o
  | leave {k a d c o r} : Pause w e sig k a d c o r → Interruption w e sig (k+1) d c r

theorem Interruption.live (h : Interruption w e sig i b c o) : Live.Tracked w e sig i b c o := by
  cases h with
  | enter p => exact p.enter
  | leave p => exact p.leave

theorem Pause.detour (p : Pause w e sig i b d c o r) :
    Resume.Detour e sig (Interruption w e sig) i b (i+2) c :=
  p.trip.detour (.enter p) (.leave p)

theorem afterPausesWith {P : Check} {R : Resume.Post} (handler : Handler w e sig)
    (h : Ready w e b) (seg : Segments b) (text : inText b.cpu.RIP)
    (check : ∀ k a c o, Edge e sig k a c o → Interruption w e sig k a c o → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (Interruption w e sig) i b k a →
      Ready w e a → Segments a → Kept b a → Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Interruption w e sig) i b k a ∧ Ready w e a ∧
        Segments a ∧ Kept b a ∧ Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,seg,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,sa,kept,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    exact step le path ha sa kept mt hf (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
  · rintro k a _ _ ⟨path,ha,sa,kept,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    obtain ⟨keep,res⟩ := Kept.resume ha p.ready p.trip p.mx
    exact ⟨_,c,p.detour.map check,⟨path.trans p.detour.span,p.ready,p.segments,kept.trans keep,
      mt.trans res,hf.trans p.trip.restore.frame⟩,p.consumes⟩

structure Retirement (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) (op : Form) : Prop where
  before : Ready w e b
  segments : Segments b
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  site : Site b.cpu.RIP op
  guard : op.guard (view b)
  tracked : Live.Tracked w e sig i b c o
  bus : ∃ t, Issued e (raiseSignal (sig i) b) t (op.eval (view b) (reading e sig op i b)) ∧
    Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Interruption w e sig k a c o ∨ ∃ op, Retirement w e sig k a c o op

theorem Checked.live (h : Checked w e sig i b c o) : Live.Tracked w e sig i b c o := by
  rcases h with p | ⟨_,step⟩
  · exact p.live
  · exact step.tracked

theorem Checked.run (h : Checked w e sig i b c o) : RunEdge w e sig i b c o :=
  RunEdge.live h.live

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ Segments c ∧ Kept b c ∧ ∃ x, Cert n x Q ∧ Matches x (view c)

theorem normal :
    Resume.Normal e sig (Checked w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site) guard'
    obtain ⟨keep,seg'⟩ := issue.kept h.world (seg.raise _) svc
    rw [eq] at res
    have checked : Checked w e sig k a c o :=
      .inr ⟨op,h,seg,clear,atSite.symm ▸ site,guard',tracked,t,issue,svc⟩
    exact ⟨n,c,o,rfl,edge,checked,
      ⟨post,seg',kept.trans ((Kept.raise a _).trans keep),_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (handler : Handler w e sig) :
    Resume.Pauses e sig (Checked w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  exact ⟨_,c,p.detour.map (fun _ _ _ _ _ hi => .inl hi),
    ⟨p.ready,p.segments,kept.trans keep,x,proof,mt.trans res⟩,p.consumes⟩

theorem followWith (handler : Handler w e sig) (h : Ready w e b) (seg : Segments b)
    (proof : Cert n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Checked w e sig) n i b
      (fun _ c => Ready w e c ∧ Segments c ∧ Kept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : Cursor w e b Q n i b := ⟨h,seg,.refl _,x,proof,mt⟩
  refine .segment (Inv := Cursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start normal (pauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,y,result,my⟩

theorem Ready.image (h : Ready w e c) (im : UserState.Image b.cpu.external)
    (hf : Frame BootPT.area b.cpu.external c.cpu.external) : UserState.Image c.cpu.external :=
  ⟨im.boot.frame hf,im.devices.frame hf,
    fun s => (im.slots s).frame (hf.mono (UserState.pages_area s)),h.tables.installed⟩

end Kernel.Proofs.Direct.SlotModel
