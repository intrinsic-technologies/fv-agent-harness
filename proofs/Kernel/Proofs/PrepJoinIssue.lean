import Kernel.Proofs.PrepJoinEarly
import Kernel.Proofs.PrepNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Early

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s : GrubBoot.State} {pc : Addr} {op : Form}

theorem Ready.interruptible {R : PrepPlan.Predicate} (h : Ready w l orig e hw z s)
    (he : EnvValid c6iMetalLayout e) (active : terminal s = false)
    (ordinary : ∀ {u}, Ready w l orig e hw z u →
      Matches (PrepCert.project s.cpu) (PrepCert.project u.cpu) →
      ∀ a, (raiseCpuSignal a u.cpu).Current_Event ≠ .NMI_Event →
      ∃ t, PrepPlan.Move e hw a u t ∧ PrepPlan.Safe w l orig t ∧ R t) :
    Stage e hw (PrepPlan.Safe w l orig) s R := by
  let I : PrepPlan.Predicate := fun u =>
    Ready w l orig e hw z u ∧ Matches (PrepCert.project s.cpu) (PrepCert.project u.cpu)
  refine Stage.interruptible I ⟨h,Matches.refl _⟩ (fun h => h.1.safe)
    (fun k => ordinary k.1 k.2) ?_
  rintro u ⟨hu,m⟩ a b pending
  have live : terminal u = false := by
    have ip : u.cpu.RIP = s.cpu.RIP := m.pc
    unfold terminal at active ⊢
    rw [ip]
    exact active
  obtain ⟨d,v,enter,ok,leave,safe,hb,ctx,r,clear⟩ :=
    PrepNmi.roundtrip he hu.boundary hu.safe hu.ctx live a b pending
  exact ⟨d,v,enter,ok,leave,⟨hu.resume r hb ctx safe,m.resume r⟩,clear⟩

theorem Ready.issueFrom (h : Ready w l orig e hw z s) (he : EnvValid c6iMetalLayout e)
    {x : View} (matchView : Matches x (PrepCert.project s.cpu))
    (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ q, inText (op.eval x q).pc ∧ Allowed (op.eval x q).write) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Ready w l orig e hw z t ∧
      ∃ q, Matches ((op.eval x q).apply x) (PrepCert.project t.cpu)) := by
  apply h.interruptible he (site.active (matchView.pc.trans ip))
  intro u hu mu a clear
  obtain ⟨t,move,post,out⟩ := hu.retire (matchView.trans mu) site ip g next a clear
  exact ⟨t,move,post.safe,post,out⟩

theorem Ready.issue (h : Ready w l orig e hw z s) (he : EnvValid c6iMetalLayout e)
    (site : Site pc op) (ip : s.cpu.RIP = pc) (g : op.guard (PrepCert.project s.cpu))
    (next : ∀ q, inText (op.eval (PrepCert.project s.cpu) q).pc ∧
      Allowed (op.eval (PrepCert.project s.cpu) q).write) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Ready w l orig e hw z t ∧
      ∃ q, Matches ((op.eval (PrepCert.project s.cpu) q).apply (PrepCert.project s.cpu))
        (PrepCert.project t.cpu)) :=
  h.issueFrom he (.refl _) site ip g next

end Kernel.Proofs.Direct.PrepJoin.Early
