import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepCertStep
import Kernel.Proofs.PrepJoinStage
import Kernel.Proofs.PrepJoinRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Retained (w : InitialWorld) (l : Loader) (original : Ram) (e : PlatformEnv)
    (hw : Hardware) (z : X86.State Unit) (s t : GrubBoot.State) : Prop where
  boundary : Boundary e hw t.cpu
  context : PrepNmi.Context false t.cpu
  safe : PrepPlan.Safe w l original t
  stable : PrepJoin.stablePart t.cpu = z
  vector : PrepJoin.VectorBound t.cpu
  pci : t.pci = s.pci
  upper : ∀ i : Fin 32, 16 ≤ i.val → t.cpu.GPR[i] = s.cpu.GPR[i]
  df : dfBit t.cpu.RFLAGS = dfBit s.cpu.RFLAGS
  flags : clearDirectionFlag (clearStatusFlags t.cpu.RFLAGS) =
    clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS)
  present : ∀ p, (peek s.cpu.external p).isSome → (peek t.cpu.external p).isSome

structure Arrived (w : InitialWorld) (l : Loader) (original : Ram) (e : PlatformEnv)
    (hw : Hardware) (z : X86.State Unit) (s : GrubBoot.State) (Q : View → Prop)
    (t : GrubBoot.State) : Prop extends Retained w l original e hw z s t where
  out : ∃ y, Q y ∧ Matches y (project t.cpu)

variable {w : InitialWorld} {l : Loader} {original : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s t u : GrubBoot.State} {x : View} {Q : View → Prop}
variable {pc : Addr} {op : Form} {n : Nat}

theorem Arrived.fixed
    (r : Arrived w l original e hw (PrepJoin.initialized c6iMetalLayout) s Q t) :
    PrepJoin.Fixed t.cpu := ⟨r.stable,r.vector⟩

theorem Arrived.backed (r : Arrived w l original e hw z s Q t)
    {range : PhysRange} (h : Backed s.cpu.external range) : Backed t.cpu.external range :=
  fun p hp => r.present p (h p hp)

theorem Retained.resume (r : Retained w l original e hw z s t)
    (canon : PrepJoin.afterReturn z = z) (safe : PrepPlan.Safe w l original u)
    (hb : Boundary e hw u.cpu) (ctx : PrepNmi.Context false u.cpu)
    (restore : PrepNmi.Restored false t u) : Retained w l original e hw z s u := by
  refine ⟨hb,ctx,safe,PrepJoin.restored_state restore r.stable canon,
    PrepJoin.resumed_vector restore.exactCpu r.vector,restore.pci.trans r.pci,?_,
    (congrArg dfBit restore.flags).trans r.df,?_,?_⟩
  · rw [restore.gpr]
    exact r.upper
  · rw [restore.flags]
    exact r.flags
  · intro p hp
    by_cases hs : PrepNmi.Scratch false p
    · exact ctx.backed p hs
    · rw [restore.frame p hs]
      exact r.present p hp

theorem Retained.ordinary (r : Retained w l original e hw z s t)
    (canon : beforeFetch z = z) (matchView : Matches x (project t.cpu))
    (site : Site pc op) (ip : x.pc = pc) (guard : op.guard x)
    (ok : ∀ sample, inText (op.eval x sample).pc ∧ Permit w l (op.eval x sample).write)
    (a : Option AsyncSignal) (clear : (raiseCpuSignal a t.cpu).Current_Event ≠ .NMI_Event) :
    ∃ u, PrepPlan.Move e hw a t u ∧ PrepPlan.Safe w l original u ∧
      ∃ sample, Retained w l original e hw z s u ∧
        Matches ((op.eval x sample).apply x) (project u.cpu) := by
  obtain ⟨g,same⟩ := site.stable matchView guard
  obtain ⟨u,sample,mv,pci,hb,allowed,book,rt⟩ :=
    site.move (s := t) r.boundary a clear (matchView.pc.trans ip) g
  obtain ⟨len,use,f,eq⟩ := site.book
  rw [eq] at book
  have post := ok sample
  rw [← same sample] at post
  have safe := rt.safe r.safe allowed post.1 post.2
  have result := rt.result
  rw [project_raise] at result
  refine ⟨u,mv,safe,sample,⟨hb,rt.context allowed (r.context.raise a),safe,
    PrepJoin.record_state (PrepJoin.raised_state r.stable a) book canon,
    PrepJoin.record_vector (r.vector.raise a) book,pci.trans r.pci,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [rt.regs,site.upper _ _ i hi]
    exact r.upper i hi
  · rw [rt.flags,site.df]
    exact r.df
  · have keep : clearDirectionFlag (clearStatusFlags u.cpu.RFLAGS) =
        clearDirectionFlag (clearStatusFlags (raiseCpuSignal a t.cpu).RFLAGS) :=
      congrArg (·.RFLAGS) rt.fixed
    rw [keep]
    rcases a with _ | (_ | _) <;> exact r.flags
  · intro p hp
    change (peek (project u.cpu).ram p).isSome
    rw [result]
    exact write_present (op.eval (project t.cpu) sample).write t.cpu.external p (r.present p hp)
  · rw [result,same sample]
    exact matchView.apply _

def Handle (w : InitialWorld) (l : Loader) (original : Ram) (e : PlatformEnv) (hw : Hardware) :
    Prop :=
  ∀ {s : GrubBoot.State}, Boundary e hw s.cpu → PrepPlan.Safe w l original s →
    PrepNmi.Context false s.cpu → terminal s = false → ∀ a b,
    (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event →
    ∃ d u, PrepPlan.Move e hw a s d ∧ PrepPlan.Safe w l original d ∧ PrepPlan.Move e hw b d u ∧
      PrepPlan.Safe w l original u ∧ Boundary e hw u.cpu ∧ PrepNmi.Context false u.cpu ∧
      PrepNmi.Restored false s u ∧ (b = none → u.cpu.Current_Event ≠ .NMI_Event)

theorem Site.stage (site : Site pc op) (ip : x.pc = pc) (guard : op.guard x)
    (ok : ∀ sample, inText (op.eval x sample).pc ∧ Permit w l (op.eval x sample).write)
    (handle : Handle w l original e hw) (canon : beforeFetch z = z)
    (resumed : PrepJoin.afterReturn z = z) (r : Retained w l original e hw z s t)
    (matchView : Matches x (project t.cpu)) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) t (fun u =>
      ∃ sample, Retained w l original e hw z s u ∧
        Matches ((op.eval x sample).apply x) (project u.cpu)) := by
  refine PrepJoin.Stage.interruptible
    (fun u => Retained w l original e hw z s u ∧ Matches x (project u.cpu))
    ⟨r,matchView⟩ (fun cur => cur.1.safe) ?_ ?_
  · intro u cur
    exact cur.1.ordinary canon cur.2 site ip guard ok
  · intro u cur a b pending
    obtain ⟨d,v,enter,first,leave,last,hb,ctx,restore,clear⟩ :=
      handle cur.1.boundary cur.1.safe cur.1.context (site.active (s := u) (cur.2.pc.trans ip)) a b pending
    exact ⟨d,v,enter,first,leave,⟨cur.1.resume resumed last hb ctx restore,
      cur.2.trans (restored restore)⟩,clear⟩

theorem Cert.run (cert : Cert w l n x Q) (handle : Handle w l original e hw)
    (canon : beforeFetch z = z) (resumed : PrepJoin.afterReturn z = z)
    (r : Retained w l original e hw z s t) (matchView : Matches x (project t.cpu)) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l original) t (Arrived w l original e hw z s Q) := by
  induction cert generalizing t with
  | done h => exact .here r.safe ⟨r,_,h,matchView⟩
  | step site ip guard ok _ ih =>
    apply (site.stage ip guard ok handle canon resumed r matchView).bind
    rintro u ⟨sample,post,eq⟩
    exact ih sample post eq

end Kernel.Proofs.Direct.PrepCert
