import Kernel.Proofs.NicBarLinkLast
import Kernel.Proofs.NicBarOnline
import Kernel.Proofs.NicExecStopBar

namespace Kernel.Proofs.Direct.NicBar.LinkDrain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Queues (x : PlatformState) : Prop where
  tx : ∃ q, x.nic.dev.tx = some q ∧ q.sqBase.isSome
  admin : x.nic.dev.adminHead = 11
  clean : x.nic.dev.ctrl.failed = false

structure Sampled (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start d h t l j : Nat) (y : PlatformState) : Prop where
  rx : RunService.BootRx e sig b t (traceWith e sig b t)
  prior : EgressRun.BeforeTx e sig b t (traceWith e sig b t)
  queues : Queues (traceWith e sig b t)
  paid : Ack.Settled e sig b start h true t (traceWith e sig b t)
  confirmed : Ack.Confirmed e sig b start h t
  off : DisabledAt (traceWith e sig b) (obsWith e sig b) d t
  load : EmptySample (traceWith e sig b) t h
  branch : EmptyBranch (traceWith e sig b) l h
  produced : (traceWith e sig b t).nic.dev.ctrl.produced = h
  order : t < l
  next : j = l+1
  path : Span e sig (RunService.NoDoorbell e sig) t (traceWith e sig b t) j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z y a : PlatformState} {start d h q i j k l t n : Nat} {up : Bool}

theorem Queues.keep (queues : Queues x) (same : persistent z.nic.dev = persistent x.nic.dev) :
    Queues z := by
  obtain ⟨q,tx,sq⟩ := queues.tx
  exact ⟨⟨q,(congrArg Ena.Device.tx same).trans tx,sq⟩,
    (congrArg Ena.Device.adminHead same).trans queues.admin,
    (congrArg (fun dev => dev.ctrl.failed) same).trans queues.clean⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Checked.sample (out : Checked w e sig b start d i x j y) (hb : Booted pin w e b)
    (rx : RunService.BootRx e sig b i x) (prior : EgressRun.BeforeTx e sig b i x)
    (queues : Queues x) (ip : y.cpu.RIP = 0x209407) :
    ∃ q t l, Sampled e sig b start d q t l j y := by
  rcases out.result with fail|⟨_,k,z,q,pass,paid,confirmed,off,test⟩
  · exact False.elim ((by decide : (0x208ed0 : Addr) ≠ 0x209407) (fail.symm.trans ip))
  obtain ⟨t,l,lo,lt,eq,before,load,branch,produced,path⟩ :=
    test.observation paid.state paid.actual paid.covered ip
  have tx := (pass.tx hb prior).span hb (before.path.map fun _ _ _ _ _ quiet => quiet.noTx)
  have control := (paid.state.throughQuiet before.path).1
  have same := control.same.trans pass.same
  have disabled := off.through control.edges paid.actual paid.covered
  exact ⟨q,t,l,before.rx (pass.rx rx),tx,queues.keep same,paid.quiet before,
    confirmed.later (by omega),disabled,load,branch,produced,lt,eq,path⟩

theorem Sampled.online (out : Sampled e sig b start d q t l j y)
    (hb : Booted pin w e b) (ready : Live.Ready w e y) (zero : FlagZero (traceWith e sig b) j)
    (pub : NicExec.FlagResult w e sig 0x209407 0x209411 1 j y n a) :
    RunService.Initialized e sig b n a ∧
      Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) n true := by
  obtain ⟨u,c,r,p,uc,cr,rt,link,store,ack⟩ := out.confirmed
  obtain ⟨queue,tx,sq⟩ := out.queues.tx
  exact observedOnline hb out.rx.active out.prior tx sq out.queues.admin out.paid.history
    link store ack out.off out.produced out.paid.paid out.queues.clean out.load out.branch
    uc cr rt out.order (by rw [out.next]; exact Nat.lt_succ_self _) out.path ready zero pub

end Kernel.Proofs.Direct.NicBar.LinkDrain
