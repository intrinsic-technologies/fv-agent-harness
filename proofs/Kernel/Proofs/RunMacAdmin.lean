import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.NicAdminHistory
import Kernel.Proofs.NicExecResponse
import Kernel.Proofs.NicExecPreserve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j : Nat} {o : StepObs}

structure Cursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a : PlatformState) : Prop where
  fresh : Fresh w e sig b k
  covers : CoveredPrefix e sig b k
  state : traceWith e sig b k = a

theorem Cursor.step (h : Cursor w e sig b k a) (hw : valid w)
    (edge : Edge e sig k a c o) (cpu : BeforeStore e (raiseSignal (sig k) a))
    (silent : Silent a c o) (ring : c.cpu.CPL = 0) : Cursor w e sig b (k+1) c := by
  obtain ⟨cov,post,out⟩ := edge.actual h.state h.covers
  refine ⟨?_,cov,post⟩
  have pre := h.state
  subst a
  subst c
  subst o
  exact h.fresh.advance hw cpu.cpu cpu.protect cpu.skip silent (by rw [ring]; decide)

def Issued (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c _ => BeforeStore e (raiseSignal (sig k) a) ∧ c.cpu.CPL = 0

theorem Issued.quiet (h : NicExec.Guarded w e sig k a c o) : Issued e sig k a c o :=
  ⟨.ordinary h,h.1.nextRing⟩

theorem Issued.bar (h : NicBar.Checked w e sig k a c o) : Issued e sig k a c o := by
  refine ⟨.bar h,?_⟩
  rcases h with irq | ⟨_,_,_,ret⟩
  · exact irq.quiet.nextRing
  · exact ret.ready.cpu.core.priv

theorem Issued.poll (h : NicAdmin.LoadCheck w e sig k a c o) : Issued e sig k a c o := by
  refine ⟨.poll h,?_⟩
  rcases h with irq | ⟨_,_,load⟩
  · exact irq.quiet.nextRing
  · exact load.after.cpu.core.priv

theorem Cursor.through (h : Cursor w e sig b k a) (hw : valid w)
    (path : Span e sig (Issued e sig) k a j c)
    (silence : Span e sig (fun _ x y z => Silent x y z) k a j c) : Cursor w e sig b j c := by
  have actual := (silence.traced h.state h.covers).2.2
  refine (path.fold (fun i x => k ≤ i ∧ (i ≤ j → Cursor w e sig b i x))
    ⟨Nat.le_refl _,fun _ => h⟩ ?_).2 (Nat.le_refl _)
  rintro i x y z ⟨lo,prior⟩ edge ⟨cpu,ring⟩
  refine ⟨Nat.le.step lo,?_⟩
  intro hi
  have cur := prior (Nat.le_of_succ_le hi)
  obtain ⟨_,post,obs⟩ := edge.actual cur.state cur.covers
  have s := actual i lo hi
  rw [cur.state,post,obs] at s
  exact cur.step hw edge cpu s ring

def Admin (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => NicAdmin.AdminEdge e sig k a c o ∧ Issued e sig k a c o

theorem Fresh.admin (f : Fresh w e sig b k) (hw : valid w)
    (hist : NicAdmin.History w e sig b k a) (path : Span e sig (Admin e sig) k a j c) :
    Fresh w e sig b j ∧ NicAdmin.History w e sig b j c := by
  refine path.fold (fun i x => Fresh w e sig b i ∧ NicAdmin.History w e sig b i x)
    ⟨f,hist⟩ ?_
  rintro i x y z ⟨g,h⟩ edge ⟨adm,cpu,ring⟩
  obtain ⟨u,v,r,s,tx,rx,bar⟩ := h.silent edge adm
  have cur : Cursor w e sig b i x := ⟨g,h.covers,h.state⟩
  exact ⟨(cur.step hw edge cpu ⟨tx,rx,bar,⟨u,v⟩,r,s⟩ ring).fresh,h.edge edge adm⟩

theorem Cursor.prologue (h : Cursor w e sig b k a) (hw : valid w)
    (cold : Service.Cold w a) (path : Span e sig (NicExec.Guarded w e sig) k a j c) :
    Cursor w e sig b j c := by
  refine (path.fold (fun i x => Cursor w e sig b i x ∧ Service.Cold w x) ⟨h,cold⟩ ?_).1
  rintro i x y z ⟨cur,pre⟩ edge g
  have next := (g.1.cold edge pre).1
  refine ⟨cur.step hw edge (.ordinary g) ?_ g.1.nextRing,next⟩
  obtain ⟨t,_,_,out,fr⟩ := g.1.completion edge
  have f := raised_fields (sig i) x
  have idle := Service.idle (e := e) (t := t) (pre.raise (sig i))
    (by rw [f.1,f.2.2.2.2.1]; exact fr.mono (fun _ hp => .inr hp))
  rw [out]
  refine ⟨idle.tx,idle.rx,?_,?_,?_⟩
  · intro _ mem
    rw [idle.mmio] at mem
    cases mem
  · rw [pre.idle]
    exact ⟨rfl,rfl⟩
  · rw [next.idle]
    exact ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.RunMac
