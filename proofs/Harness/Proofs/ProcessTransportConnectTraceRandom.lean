import Harness.Proofs.ProcessTransportConnectLow
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectThroughSpec
import Harness.Proofs.ProcessTransportConnectLinked
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessServiceCallsHelper
import Harness.Proofs.LibFieldsDest

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open _root_.Harness.Proofs.ServiceObservable (TlsHelperPC)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {s a b u : Slot.CPU} {n : Nat} {vs : List Word}

theorem RandomRequest.destinations (req : RandomRequest s a n vs)
    (lo : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) :
    ServiceTrace.Destinations a := by
  have len : (gpr a 6).toNat = 6 := by rw [req.length]; rfl
  have top := (stackPtr s).isLt
  have size := req.depth
  have off : (gpr a 7).toNat = (stackPtr a).toNat + 2 := by
    rw [req.buffer,BitVec.toNat_add_of_lt] <;> simp only [show (2 : Word).toNat = 2 by rfl] <;> omega
  refine ⟨fun h => False.elim ((by decide : (33 : Word) ≠ 0) (req.number.symm.trans h)),
    fun h => False.elim ((by decide : (33 : Word) ≠ 32) (req.number.symm.trans h)),fun _ => ?_⟩
  rw [len]
  have bottom : 0x103ef1000 ≤ (gpr a 7).toNat := by
    change 0x103ef1000 + 40 ≤ _ at lo
    omega
  have loDst : Launch.Machine.dstEnd ≤ 0x103ef1000 := by decide
  exact ⟨req.span,⟨by omega,.inr (Nat.le_trans loDst bottom),.inr bottom⟩,
    by omega,.inr (by omega)⟩

private theorem randomProtected (p : At b 0x2c5) :
    ∃ t, ProtectedPath b t (if !(gpr b 0 == 6) then 0x3b7 else 0x2cf) ∧
      gpr t = gpr b := by
  obtain ⟨x,px,gx,ex⟩ := (ProtectedPath.start p).plain (op := op2c5 p.wide) 0x2c9
    (pinned2c5 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := px.branch (op := op2c9 p.wide) 0x3b7 0x2cf 5
    (pinned2c9 p.wide) px.ip rfl rfl
  have f : CoreTransfer.status x = cmpSpec (gpr b 0) 6 := sameFlags ex.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pt
  exact ⟨t,pt,gt.trans gx⟩

variable {env : Environment Slot.Mem}

theorem RandomRequest.resumeProtected (r : RandomRequest s a n vs)
    (edge : env.syscall a b) (ready : ReadyToStep b) (ip : b.RIP = pcAt 0x2c5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b)
    (change : Binary.Change a b (gpr a 7).toNat ((gpr a 7).toNat+6)) :
    ∃ t, RandomBack env s a b t n vs ∧ ProtectedWalk b t := by
  have limit := (stackPtr s).isLt
  have size := r.depth
  have off : (gpr a 7).toNat = (stackPtr a).toNat + 2 := by
    rw [r.buffer,BitVec.toNat_add_of_lt] <;> simp only [show (2 : Word).toNat = 2 by rfl] <;> omega
  have high : (stackPtr a + 8).toNat = (stackPtr a).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have low : 0x100300000 ≤ (stackPtr a).toNat := r.frame.bank.free.low
  have code := r.frame.next change (by change 0x100026d6b ≤ _; omega)
  have bank : Bank b n (memLoad b.external (stackPtr b) 64 ::
      gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
    refine ⟨?_,?_,rfl,?_⟩
    · rw [sp]; exact r.frame.bank.free.move change
    · rw [sp]; exact change.read r.frame.bank.used.1
    · rw [sp]; exact r.frame.bank.used.2.2.move change (by omega)
  have syscall : Mixed env a b [.syscall a b] :=
    .syscall r.frame.rip r.frame.ready r.frame.mapped pinned2c3 edge
  obtain ⟨t,pt,gt⟩ := randomProtected ⟨code,ready,r.frame.wide,ip⟩
  have st : stackPtr t = stackPtr b := congrFun gt 4
  have bp : gpr t 5 = stackPtr t + 32 := by rw [gt,saved 5 (by decide),r.bp,st,sp]
  refine ⟨t,?_,pt.safe⟩
  refine ⟨Mixed.prepend (CertWalk.forget (zone := SiteScope.all) r.path) (syscall.append pt.walk.forget),CleanProtectedWalk.forgetWalk pt.walk,
    ⟨_,pt.mapped,pt.wide,pt.ready,pt.ip,bank.same st pt.mem⟩,
    by rw [st,sp]; exact size,?_,?_,?_,?_,?_,?_⟩
  · rw [st,sp]
    exact (r.delta.then (change.expand (by omega) (by omega))).then (.still pt.mem)
  · rw [bp,BitVec.add_assoc]; rfl
  · rw [bp,BitVec.add_assoc]; rfl
  · rw [gt,saved 3 (by decide),r.timeout]
  · rw [gt,saved 14 (by decide),r.resend]
  · intro j ok ne3 ne5 ne14
    have keep : ∀ k ∈ preserved, k ≠ 3 → k ≠ 5 → k ≠ 14 →
        k ∉ ([0,2,3,4,5,6,7,14] : List Reg) := by decide
    rw [gt,saved j ok,r.keep j (keep j ok ne3 ne5 ne14)]

theorem RandomRequest.traceUntilReturn {r : KernelRun} {k i t : Nat} (req : RandomRequest s a n vs)
    (dispatch : ServiceTrace.Dispatch) (run : ServiceTrace.Run r k t)
    (lo : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat)
    (ki : k ≤ i) (it : i ≤ t) (entry : Boundary r i a) :
    ConnectTrace.UntilReturn r k t i fun l =>
      i < l ∧ ∃ b u, Boundary r l b ∧ RandomBack (physicalEnv r k t) s a b u n vs ∧
        ProtectedWalk b u ∧ CleanLow r i l := by
  have issued := dispatch run.horizon run.view run.dispatch req.code ki it entry
  have heap (j : Nat) (_ij : i ≤ j) (_jt : j < t) (here : Boundary r j a) :
      LibFields.HeapIssue r j := by
    have top := (stackPtr s).isLt
    have size := req.depth
    have off : (gpr a 7).toNat = (stackPtr a).toNat + 2 := by
      rw [req.buffer,BitVec.toNat_add_of_lt] <;> simp only [show (2 : Word).toNat = 2 by rfl] <;> omega
    have high : 0x100160390 ≤ (gpr a 7).toNat := by
      change 0x103ef1000 + 40 ≤ _ at lo
      omega
    exact LibFields.HeapIssue.outside here
      ⟨fun h => False.elim ((by decide : (33 : Word) ≠ 0) (req.number.symm.trans h)),
       fun h => False.elim ((by decide : (33 : Word) ≠ 32) (req.number.symm.trans h)),
       fun _ => .inr high⟩
  have pc : TlsHelperPC a.RIP := by
    rw [req.frame.rip]
    unfold TlsHelperPC
    decide
  rcases ConnectTrace.helperUntilReturn (issued.helperSources (k := k) (req.destinations lo) (by rw [req.number]; decide)
      pc heap (by rw [req.frame.rip]; decide)) with
    done | ⟨l,il,lt,steps,j,ij,jl,before,call,ret,_,sources⟩
  · exact .inl done
  have live : BoundaryBacked 0 (r.state l) :=
    run.view.backed 0 l (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeRandom before.agree req.frame.ready before.mapped live
    ret.restore req.number req.length req.span
  have ip : b.RIP = pcAt 0x2c5 := by
    rw [back.ip,call.pc,req.frame.rip]
    rfl
  have after := ret.boundary run.view (by omega) lt back
  have edge : (physicalEnv r k t).syscall a b :=
    ⟨j,l,by omega,lt,before,call.call,ret.next,after⟩
  obtain ⟨u,out,path⟩ := req.resumeProtected edge back.ready ip back.sp back.saved back.delta
  refine .inr ⟨l,il,lt,steps,by omega,b,u,after,out,path,?_⟩
  intro m x y user
  rw [sources m x y user,req.frame.rip]
  decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport
