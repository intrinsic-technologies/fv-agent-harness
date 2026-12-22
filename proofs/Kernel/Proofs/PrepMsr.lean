import Kernel.Proofs.PrepMsrFlags
import Kernel.Proofs.PrepCertStep
import Kernel.Proofs.PrepNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

structure CallReady (e : PlatformEnv) (hw : Hardware) (w : InitialWorld) (l : Loader)
    (orig : Ram) (start t : GrubBoot.State) : Prop extends Exit e hw w l orig start t where
  flags : clearDirectionFlag (clearStatusFlags t.cpu.RFLAGS) = 2

variable {e : PlatformEnv} {hw : Hardware} {w : InitialWorld} {l : Loader} {orig : Ram}
variable {start s : GrubBoot.State} {pc next : Addr} {r : Registers} {z : Stable}
variable {op : Form} {f : Registers → Registers} {n : Nat}

theorem Checkpoint.setupMove (cur : Checkpoint e hw w l orig start pc r z s) (hz : Canonical z)
    (ins : Setup pc next op f) (reg : Regular op) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    ∃ t, PrepPlan.Move e hw a s t ∧ PrepPlan.Safe w l orig t ∧
      Checkpoint e hw w l orig start next (f r) z t := by
  have site := ins.site reg
  obtain ⟨t,q,edge,pci,boundary,ok,book,real⟩ :=
    site.move (s := s) cur.boundary a clear cur.ip (ins.guard _)
  have post := cur.setup hz ins reg a q pci boundary ok book real
  exact ⟨t,edge,post.safe,post⟩

theorem Sequence.stage (seq : Sequence n pc r z) (he : EnvValid c6iMetalLayout e)
    (hz : Canonical z)
    (cur : Checkpoint e hw w l orig start pc r z s) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Exit e hw w l orig start t ∧
      clearDirectionFlag (clearStatusFlags t.cpu.RFLAGS) =
        clearDirectionFlag (clearStatusFlags start.cpu.RFLAGS)) := by
  have issue {pc r z u} (h : Checkpoint e hw w l orig start pc r z u)
      (canonical : Canonical z) (active : ∀ {v : GrubBoot.State}, v.cpu.RIP = pc → terminal v = false)
      {R : PrepPlan.Predicate} (ordinary : ∀ {v}, Checkpoint e hw w l orig start pc r z v →
        ∀ a, (raiseCpuSignal a v.cpu).Current_Event ≠ .NMI_Event →
          ∃ t, PrepPlan.Move e hw a v t ∧ PrepPlan.Safe w l orig t ∧ R t) :
      Stage e hw (PrepPlan.Safe w l orig) u R := by
    refine Stage.interruptible (Checkpoint e hw w l orig start pc r z) h (fun k => k.safe) ordinary ?_
    intro v k a b pending
    obtain ⟨t,y,enter,ht,leave,hy,bd,ctx,res,clear⟩ :=
      PrepNmi.roundtrip he k.boundary k.safe k.context (active k.ip) a b pending
    exact ⟨t,y,enter,ht,leave,k.restored canonical res hy bd ctx,clear⟩
  induction seq generalizing s with
  | stop out => exact .here cur.safe ⟨cur.toReady.exit out,cur.flags⟩
  | setup ins reg _ ih =>
    have step := issue cur hz (ins.site reg).active (fun h => h.setupMove hz ins reg)
    exact step.bind fun post => ih hz post
  | control site args _ ih =>
    have step := issue cur hz site.active (fun h => h.control hz site args)
    exact step.bind fun post => ih (site.canonical hz) post

theorem programWithFlags {cpu : Cpu} (he : EnvValid c6iMetalLayout e) (hb : PrepCert.Boundary e hw s.cpu)
    (safe : PrepPlan.Safe w l orig s) (ctx : PrepNmi.Context false s.cpu)
    (ip : s.cpu.RIP = 0x2002e6) (state : stablePart s.cpu = beforeMsr cpu)
    (vector : VectorBound s.cpu) (rsp : s.cpu.GPR[4] = 0x1240000)
    (upper : Upper s.cpu.GPR) (df : DirectionFlagClear s.cpu.RFLAGS) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Exit e hw w l orig s t ∧
      clearDirectionFlag (clearStatusFlags t.cpu.RFLAGS) =
        clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS)) :=
  (sequence (cpu := cpu) s.cpu.GPR rsp upper).stage he startCanonical
    ⟨⟨⟨safe,ctx,ip,rfl,state,vector,df,rfl,Frame.refl _⟩,hb⟩,rfl⟩

theorem program {cpu : Cpu} (he : EnvValid c6iMetalLayout e) (hb : PrepCert.Boundary e hw s.cpu)
    (safe : PrepPlan.Safe w l orig s) (ctx : PrepNmi.Context false s.cpu)
    (ip : s.cpu.RIP = 0x2002e6) (state : stablePart s.cpu = beforeMsr cpu)
    (vector : VectorBound s.cpu) (rsp : s.cpu.GPR[4] = 0x1240000)
    (upper : Upper s.cpu.GPR) (df : DirectionFlagClear s.cpu.RFLAGS)
    (flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2) :
    Stage e hw (PrepPlan.Safe w l orig) s (CallReady e hw w l orig s) := by
  exact (programWithFlags he hb safe ctx ip state vector rsp upper df).weaken
    fun h => ⟨h.1,h.2.trans flags⟩

end Kernel.Proofs.Direct.PrepMsr
