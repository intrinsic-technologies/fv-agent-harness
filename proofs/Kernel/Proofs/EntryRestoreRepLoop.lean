import Kernel.Proofs.EntryRestoreRepTiming
import Kernel.Proofs.EntryRestoreRepProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {j : Wipe} {i k start : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a b c d : PlatformState} {o r : StepObs} {sig : SignalSchedule}

structure Running (w : InitialWorld) (e : PlatformEnv) (j : Wipe)
    (b : PlatformState) (i : Nat) (a : PlatformState) : Prop where
  cur : Cursor j i a
  ready : Live.Ready w e (normalized a)
  regs : j.update j.count a.cpu.GPR = j.update j.count b.cpu.GPR
  flags : (normalized a).cpu.RFLAGS = b.cpu.RFLAGS
  es : a.cpu.ES = b.cpu.ES
  zeroed : j.filled i a.cpu.external
  keep : Frame (fun p => ¬ j.area p ∧ Resume.StableByte w p) b.cpu.external a.cpu.external

structure Exit (w : InitialWorld) (e : PlatformEnv) (j : Wipe)
    (b c : PlatformState) : Prop where
  ready : Live.Ready w e c
  ip : c.cpu.RIP = j.endPc
  regs : c.cpu.GPR = j.update j.count b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  es : c.cpu.ES = b.cpu.ES
  root : c.cpu.CR3 = 0x1a00000
  pt : BootPT.Ready c.cpu.external
  zeroed : j.filled j.count c.cpu.external
  keep : Frame (fun p => ¬ j.area p ∧ Resume.StableByte w p) b.cpu.external c.cpu.external
  clear : ¬ Resume.Pending c

omit [Kernel.Proofs.NetworkConfig] in
theorem update_update (j : Wipe) (i k : Nat) (g : Runtime.Array 32 Addr) :
    j.update k (j.update i g) = j.update k g := by
  apply Vector.ext
  intro r hr
  by_cases one : r = 1
  · subst r
    simp [update]
  by_cases seven : r = 7
  · subst r
    simp [update]
  simp (disch := omega) [update]

theorem Running.initial (h : Cursor j 0 b) (pre : Live.Ready w e b) :
    Running w e j b 0 b := by
  have eq : normalized b = b := normalized_eq pre.cpu.run.repeatClear pre.cpu.run.rf
  refine ⟨h,eq.symm ▸ pre,rfl,congrArg (fun a => a.cpu.RFLAGS) eq,rfl,?_,.refl _⟩
  intro u hu
  omega

theorem Running.raise (h : Running w e j b i a) (x : Option AsyncSignal) :
    Running w e j b i (raiseSignal x a) := by
  have ready : Live.Ready w e (normalized (raiseSignal x a)) := by
    rw [normalize_raise]
    exact h.ready.raise x
  refine ⟨h.cur.raise x,ready,?_,?_,?_,?_,?_⟩
  all_goals rcases x with _ | (_ | _) <;>
    first | exact h.regs | exact h.flags | exact h.es | exact h.zeroed | exact h.keep

theorem Running.resume (h : Running w e j b i a)
    (trip : Resume.RoundTrip w e sig k a d c o r) (pre : Live.Ready w e (normalized c))
    (es : c.cpu.ES = a.cpu.ES) (root : c.cpu.CR3 = a.cpu.CR3) :
    Running w e j b i c := by
  have hw := h.ready.cpu.world
  refine ⟨h.cur.resume hw trip es root,pre,?_,(resumedFlags trip).trans h.flags,es.trans h.es,
    h.zeroed.frame (Nat.le_of_lt h.cur.left) hw trip.restore.frame,
    h.keep.trans (trip.restore.frame.mono fun _ hp => hp.2)⟩
  rw [trip.restore.resumes.2.2.1,h.regs]

theorem Running.advance (h : Running w e j b i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) (clear : ¬ Resume.Pending c) :
    Running w e j b (i+1) c ∨ (i+1 = j.count ∧ Exit w e j b c) := by
  have hw := h.ready.cpu.world
  have flags := Cursor.flags h.ready svc
  have es : c.cpu.ES = b.cpu.ES := (congrArg (·.ES) svc.cpu).trans h.es
  have zeroed := h.cur.progress svc hw h.zeroed
  have keep := h.keep.trans (h.cur.keep svc)
  rcases Nat.eq_or_lt_of_le h.cur.left with last | more
  · right
    refine ⟨last,h.cur.finished h.ready svc last,(h.cur.nextIp svc).trans (ite_eq_left last),
      ?_,flags.1.trans h.flags,es,(congrArg (·.CR3) svc.cpu).trans h.cur.root,
      h.cur.pt.frame (h.cur.tables svc hw),last ▸ zeroed,keep,clear⟩
    rw [h.cur.regs svc,show i+1 = j.count from last,h.regs]
  · left
    refine ⟨h.cur.more h.ready svc more,h.cur.ready h.ready svc,?_,?_,es,zeroed,keep⟩
    · rw [h.cur.regs svc,update_update,h.regs]
    · have eq : clearResumeFlag c.cpu = c.cpu := congrArg Prod.snd (setRF_zero_run c.cpu flags.2)
      change (clearResumeFlag c.cpu).RFLAGS = _
      rw [eq,flags.1,h.flags]

def Inv (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (j : Wipe)
    (start : Nat) (b : PlatformState) : Resume.Assertion Nat := fun i k a =>
  (Running w e j b i a ∨ (i = j.count ∧ Exit w e j b a)) ∧
  ∀ stop, Timing sig k (Resume.Pending a) (j.count-i) stop →
    Timing sig start (Resume.Pending b) j.count stop

def Post (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (j : Wipe)
    (start : Nat) (b : PlatformState) : Resume.Post := fun k c =>
  Exit w e j b c ∧ Timing sig start (Resume.Pending b) j.count k

theorem Inv.initial (h : Cursor j 0 b) (pre : Live.Ready w e b) :
    Inv w e sig j start b 0 start b :=
  ⟨.inl (.initial h pre),fun _ time => time⟩

theorem Inv.running (h : Inv w e sig j start b i k a) (more : i ≠ j.count) :
    Running w e j b i a := h.1.resolve_right fun done => more done.1

theorem Inv.exit (h : Inv w e sig j start b i k a) (done : i = j.count) :
    Post w e sig j start b k a := by
  have out := h.1.resolve_left fun run => Nat.ne_of_lt run.cur.left done
  exact ⟨out.2,h.2 k (by rw [done,Nat.sub_self]; exact .done)⟩

theorem Inv.resume (h : Inv w e sig j start b i k a) (more : i ≠ j.count)
    (eligible : Resume.Eligible sig k a) (trip : Resume.RoundTrip w e sig k a d c o r)
    (pending : Resume.Pending c ↔ sig (k+1) = some .nmi)
    (pre : Live.Ready w e (normalized c)) (es : c.cpu.ES = a.cpu.ES)
    (root : c.cpu.CR3 = a.cpu.CR3) : Inv w e sig j start b i (k+2) c :=
  let run := h.running more
  ⟨.inl (run.resume trip pre es root),
    fun stop t => h.2 stop (Timing.interrupt eligible pending t (Nat.sub_pos_of_lt run.cur.left))⟩

theorem Inv.advance (h : Inv w e sig j start b i k a) (more : i ≠ j.count)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) a)) (carry : Resume.Carries sig k a c)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) (j.postCpu i e (raiseSignal (sig k) a)) c o) :
    Inv w e sig j start b (i+1) (k+1) c := by
  have run := h.running more
  refine ⟨(run.raise (sig k)).advance svc (fun p => clear (carry p)),?_⟩
  intro stop t
  apply h.2 stop
  have := run.cur.left
  rw [show j.count-i = (j.count-(i+1))+1 by omega]
  exact Timing.ordinary clear carry t

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
