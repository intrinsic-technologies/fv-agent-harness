import Kernel.Proofs.CertificateLift
import Kernel.Proofs.PlanCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b c : PlatformState} {I : PlatformState → Prop} {P : Check}
variable {i j k n : Nat} {pc : Addr} {op : Form} {x : View} {Q : View → Prop}

theorem Cert.cost (proof : Cert n x Q) (start : Reached w e sig b₀ i b)
    (hx : Matches x (view b)) (inv : I b) (h : Rules w e sig b₀ P I) :
    Resume.PlanCost e sig P n i b (Arrived w e sig b₀ Q I) := by
  have init : Cursor w e sig b₀ Q I n i b := ⟨start,inv,x,proof,hx⟩
  refine .segment init h.normal h.pauses id (fun rel => rel) (fun z => z) ?_
  rintro _ _ _ rfl cur
  exact cur.arrive

def reading (e : PlatformEnv) (sig : SignalSchedule) (op : Form) (i : Nat) (b : PlatformState) :=
  sampleAt (input e (raiseSignal (sig i) b)) op.bytes.length b.tsc

theorem Site.measured (s : Site pc op) (hb : Boundary w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (eq : (view b).pc = pc) (g : op.guard (view b)) :
    ∃ c, Edge e sig i b c {} ∧ Retired w e (raiseSignal (sig i) b) c
      (op.eval (view b) (reading e sig op i b)) := by
  have hr := hb.raise (sig i)
  have hx := view_raise (sig i) b
  have iv : (raiseSignal (sig i) b).cpu.RIP = pc := (congrArg View.pc hx).trans eq
  have raw := Verified.issue s.checked hr clear (iv.symm ▸ s.bytes) (hx.symm ▸ g)
  rw [hx,(raised_fields (sig i) b).2.1] at raw
  obtain ⟨c,hc,rt⟩ := raw.retire hr
  exact ⟨_,hc,rt⟩

structure Sampled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (I : PlatformState → Prop) (i : Nat) (x : View) (op : Form)
    (j : Nat) (c : PlatformState) : Prop where
  reached : Reached w e sig b₀ j c
  inv : I c
  issued : ∃ k, i ≤ k ∧ j = k+1 ∧
    Matches x (view (traceWith e sig b₀ k)) ∧
    ¬ Resume.Pending (raiseSignal (sig k) (traceWith e sig b₀ k)) ∧
    Edge e sig k (traceWith e sig b₀ k) c {} ∧
    Matches ((op.eval x (reading e sig op k (traceWith e sig b₀ k))).apply x) (view c)

private def BeforeOrAfter (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (I : PlatformState → Prop) (i : Nat) (x : View) (op : Form)
    (n k : Nat) (b : PlatformState) : Prop :=
  (n = 1 ∧ Reached w e sig b₀ k b ∧ I b ∧ i ≤ k ∧ Matches x (view b)) ∨
  (n = 0 ∧ Sampled w e sig b₀ I i x op k b)

theorem Site.cost (site : Site pc op) (hpc : x.pc = pc) (g : op.guard x)
    (start : Reached w e sig b₀ i b) (hx : Matches x (view b)) (inv : I b)
    (h : Rules w e sig b₀ P I) :
    Resume.PlanCost e sig P 1 i b (Sampled w e sig b₀ I i x op) := by
  let A := BeforeOrAfter w e sig b₀ I i x op
  have init : A 1 i b := .inl ⟨rfl,start,inv,Nat.le_refl _,hx⟩
  refine .segment (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) init ?_ ?_ id (fun rel => rel) (fun z => z) ?_
  · rintro n k t cur more ng
    rcases cur with ⟨rfl,reach,safe,le,mt⟩ | ⟨z,_⟩
    case inr => exact (more z).elim
    have hn : ¬ Resume.Pending (raiseSignal (sig k) t) := by
      have hr := reach.hb.raise (sig k)
      exact fun hp => ng ⟨hp,hr.free,hr.run.movss⟩
    obtain ⟨g',eq⟩ := site.stable mt g
    have ip : t.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨c,edge,rt⟩ := site.measured reach.hb hn ip g'
    have ord : Ordinary w e sig k t c {} := ⟨rfl,ip.symm ▸ site.bytes.1,_,rt,
      site.proofAt reach.hb hn ip g'⟩
    obtain ⟨p,safe'⟩ := h.step safe edge ord
    refine ⟨0,c,{},rfl,edge,p,.inr ⟨rfl,reach.step edge rt.post,safe',k,le,rfl,?_⟩,ord.carry⟩
    rw [reach.actual]
    refine ⟨mt,hn,edge,?_⟩
    rw [rt.result,view_raise,eq]
    exact mt.apply _
  · rintro n k t cur more go
    rcases cur with ⟨rfl,reach,safe,le,mt⟩ | ⟨z,_⟩
    case inr => exact (more z).elim
    have ip : t.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨d,c,o,r,trip,hc,safe',p,q,cons⟩ := h.handle reach safe (ip.symm ▸ site.bytes.1) go
    have det := trip.detour p q
    obtain ⟨cov,hj,_⟩ := det.span.traced reach.actual reach.covered
    exact ⟨_,_,det,.inl ⟨rfl,⟨hc,hj,cov⟩,safe',Nat.le_trans le (Nat.le_add_right k 2),
      mt.trans (resume_matches reach.hb hc trip)⟩,cons⟩
  · rintro _ _ _ rfl (⟨bad,_⟩ | ⟨_,done⟩)
    · cases bad
    · exact done

end Kernel.Proofs.Direct
