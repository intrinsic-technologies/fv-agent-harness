import Kernel.Proofs.Certificate
import Kernel.Proofs.ResumeRoundTrip

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {b₀ b c d : PlatformState}
variable {sig : SignalSchedule} {i j n : Nat} {o r : StepObs} {P : Check} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.stable (hw : valid w) {p} (hp : Inputs p) : Resume.StableByte w p := by
  unfold Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at hp
  constructor
  · change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
    omega
  · intro h
    have hd := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid h
    unfold NicMemory at hd
    rw [nic_addr hw] at hd
    change DeviceSafe p at hd
    unfold DeviceSafe at hd
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem flag_rf {x y : BitVec 64} (hx : x.extractLsb' 16 1 = 0)
    (hy : y.extractLsb' 16 1 = 0) (he : x &&& ~~~RF_MASK = y &&& ~~~RF_MASK) : x = y := by
  unfold RF_MASK at he
  bv_kernel

theorem resume_matches (hb : Boundary w e b) (hc : Boundary w e c)
    (trip : Resume.RoundTrip w e sig i b d c o r) : Matches (view b) (view c) := by
  have q := trip.restore.resumes
  refine ⟨q.2.1,q.2.2.1,?_,trip.restore.frame.mono (fun _ => Inputs.stable hb.world)⟩
  exact flag_rf hc.run.rf.1 hb.run.rf.1 q.2.2.2.1

structure Reached (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) : Prop where
  hb : Boundary w e b
  actual : traceWith e sig b₀ i = b
  covered : CoveredPrefix e sig b₀ i

theorem Reached.step (h : Reached w e sig b₀ i b) (edge : Edge e sig i b c o)
    (hc : Boundary w e c) : Reached w e sig b₀ (i+1) c :=
  ⟨hc,(edge.actual h.actual h.covered).2.1,(edge.actual h.actual h.covered).1⟩

variable {I : PlatformState → Prop}

def Handler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (P : Check) (I : PlatformState → Prop) : Prop :=
  ∀ {i b}, Reached w e sig b₀ i b → I b → inText b.cpu.RIP → Resume.Eligible sig i b →
    ∃ d c o r, Resume.RoundTrip w e sig i b d c o r ∧ Boundary w e c ∧ I c ∧
      P i b d o ∧ P (i+1) d c r ∧ Resume.Consumes sig i b (i+2) c

structure Rules (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (P : Check) (I : PlatformState → Prop) : Prop where
  step : ∀ {k x y o}, I x → Edge e sig k x y o →
    Ordinary w e sig k x y o → P k x y o ∧ I y
  handle : Handler w e sig b₀ P I

def Cursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (Q : View → Prop) (I : PlatformState → Prop) : Resume.Assertion Nat :=
  fun n i b => Reached w e sig b₀ i b ∧ I b ∧ ∃ x, Cert n x Q ∧ Matches x (view b)

theorem Rules.normal (h : Rules w e sig b₀ P I) :
    Resume.Normal e sig P (Resume.Eligible sig) (Cursor w e sig b₀ Q I)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨reach,inv,x,proof,hx⟩ more ng
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc g cont =>
    have hn : ¬ Resume.Pending (raiseSignal (sig i) b) := by
      have hr := reach.hb.raise (sig i)
      exact fun hp => ng ⟨hp,hr.free,hr.run.movss⟩
    obtain ⟨g',eq⟩ := site.stable hx g
    obtain ⟨c,sample,edge,rt⟩ := site.step reach.hb hn (hx.pc.trans hpc) g'
    have ip : b.cpu.RIP = pc := hx.pc.trans hpc
    have ord : Ordinary w e sig i b c {} := ⟨rfl,ip.symm ▸ site.bytes.1,_,rt,
      site.proofAt reach.hb hn (hx.pc.trans hpc) g'⟩
    obtain ⟨p,inv'⟩ := h.step inv edge ord
    refine ⟨n,c,{},rfl,edge,p,⟨reach.step edge rt.post,inv',_,cont sample,?_⟩,ord.carry⟩
    rw [rt.result,view_raise,eq]
    exact hx.apply _

theorem Rules.pauses (h : Rules w e sig b₀ P I) :
    Resume.Pauses e sig P (Resume.Eligible sig) (Cursor w e sig b₀ Q I) (fun n => n = 0) := by
  rintro n i b ⟨reach,inv,x,proof,hx⟩ more go
  have pc : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ a _ site hp _ _ =>
      have eq : b.cpu.RIP = a := hx.pc.trans hp
      rw [eq]; exact site.bytes.1
  obtain ⟨d,c,o,r,trip,hc,inv',p,q,cons⟩ := h.handle reach inv pc go
  have det := trip.detour p q
  obtain ⟨cov,hj,_⟩ := det.span.traced reach.actual reach.covered
  exact ⟨_,_,det,⟨⟨hc,hj,cov⟩,inv',x,proof,hx.trans (resume_matches reach.hb hc trip)⟩,cons⟩

def Arrived (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (Q : View → Prop) (I : PlatformState → Prop) : Resume.Post :=
  fun j c => Reached w e sig b₀ j c ∧ I c ∧ ∃ y, Q y ∧ Matches y (view c)

theorem Cursor.arrive (h : Cursor w e sig b₀ Q I 0 i b) : Arrived w e sig b₀ Q I i b := by
  obtain ⟨reach,inv,y,fin,m⟩ := h
  cases fin with
  | done post => exact ⟨reach,inv,y,post,m⟩

theorem Cursor.lower {m} (path : Resume.Lift e sig P (Resume.Eligible sig)
    (Cursor w e sig b₀ Q I) (fun n m => n = m+1) n i b m j c) : i+n ≤ j+m := by
  induction path with
  | zero => exact Nat.le_refl _
  | snoc _ hop ih =>
    have := hop.lt
    cases hop with
    | normal _ eq _ _ _ => omega
    | pause => omega

theorem Cert.finish {x : View} {cut} (proof : Cert n x Q) (start : Reached w e sig b₀ i b)
    (hx : Matches x (view b)) (inv : I b) (h : Rules w e sig b₀ P I)
    (stop : Resume.Ceases sig cut) :
    ∃ j c, Span e sig P i b j c ∧ i+n ≤ j ∧ j ≤ i+n+2*Resume.budget sig cut i b ∧
      Arrived w e sig b₀ Q I j c := by
  have init : Cursor w e sig b₀ Q I n i b := ⟨start,inv,x,proof,hx⟩
  obtain ⟨m,j,c,path,done,upper⟩ := Resume.complete (e := e) (sig := sig) (P := P)
    (G := Resume.Eligible sig) (Inv := Cursor w e sig b₀ Q I) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) h.normal h.pauses id
    (by intro a a' ha; subst a; exact Nat.lt_succ_self _) stop init
  subst m
  have low := Cursor.lower path
  dsimp only [Resume.cost,id] at upper
  exact ⟨j,c,path.span,by omega,by omega,path.finish.arrive⟩

end Kernel.Proofs.Direct
