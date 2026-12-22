import Kernel.Proofs.FlowCertTransportEarlyHeader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.Drain
open EntryRestore.Nic.Link (counter)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p pc more stop : Addr} {op : UInt8} {up : Bool} {start : Nat}

theorem drainContinue (code : Header.Sites p op)
    (pre : Drain.Entry w e sig b start p op (n+1) h up i x)
    (initial : Scan w e sig op i x k a)
    (head : a.cpu.GPR[counter op].toNat = h+1)
    {level : Bool} (saved : Saved e sig b start (h+1) level k a)
    (tail : Counted w e sig p stop n k a j y) :
    Finished w e sig b start stop op (n+1) h i x j y ∨
      (0 < n ∧ Scan w e sig op i x j y ∧ Drain.Entry w e sig b start p op n (h+1) level j y) := by
  have path := initial.trans (Scan.count tail saved.state)
  have now := saved.quiet tail.toGroupSpan
  have after : y.cpu.GPR[counter op].toNat = h+1 := by rw [tail.head code,head]
  by_cases last : n = 0
  · exact .inl ⟨path,tail.next.trans (ite_eq_left last),.inr (tail.full last),
      h+1,level,by omega,by omega,after,now,by omega⟩
  obtain ⟨bp,base⟩ := path.base code
  exact .inr ⟨by omega,path,path.ready,⟨tail.next.trans (ite_eq_right last),
    bp.trans pre.head.bp,after,base.trans pre.head.base,now.state⟩,tail.count,now⟩

theorem drainPlanKept (code : Header.Route p pc more stop op) (budget : Drain.Counter p more stop)
    (he : EnvValid c6iMetalLayout e) (n : Nat) (positive : 0 < n)
    (small : n ≤ 16) (fits : h+n < 2^32)
    (pre : Drain.Entry w e sig b start p op n h up i x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Finished w e sig b start stop op n h i x) := by
  induction n generalizing i x h up with
  | zero => omega
  | succ n ih =>
    apply (headerPlanKept code (i := i) (sig := sig) he pre.ready pre.head).bind
    intro k a body
    obtain ⟨regs,route⟩ := Drain.action code.toSites (by omega) pre.saved body
    have initial := Scan.iteration body regs
    rcases route with ⟨exit,status,head,saved⟩|⟨ip,head,level,saved⟩
    · exact .here ⟨initial,exit,status,h,up,Nat.le_refl _,by omega,head,saved,
        fun _ => pre.saved.sameWord saved⟩
    have off : 1 ∉ changed op := by rcases code.which with rfl|rfl <;> decide
    have count := (regs 1 (by decide) off).trans pre.count
    apply (drainCountKept budget (i := k) (sig := sig) he body.ready ip count (by omega)).bind
    intro l z tail
    rcases drainContinue code.toSites pre initial head saved tail with done|⟨pos,path,next⟩
    · exact .here done
    exact (ih pos (by omega) (by omega) next).weaken fun rest =>
      Finished.prepend path rest

end Kernel.Proofs.Direct.NetRun.Early
