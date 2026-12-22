import Kernel.Proofs.NicAdminMacCopy
import Kernel.Proofs.FlowCertEarlySpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac.Copy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicExec EgressRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {a b c b₀ : PlatformState} {u : Fin 6}

structure Written (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (u : Fin 6)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  pc : c.cpu.RIP = 0x209a7f
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  frame : Frame (Resume.StableByte w) (memStore b.cpu.external (MacLog.addr u)
    (MacLog.byte w u).toBitVec) c.cpu.external
  last : ∃ k a o, j = k+1 ∧ Span e sig (PC.protect (Guarded w e sig)) i b k a ∧
    Live.Witness w e sig 0x209a79 copyOp k a c o ∧
    (view a).reg 0 = index u.val ∧ ((view a).reg 1).setWidth 8 = (MacLog.byte w u).toBitVec

def Storing (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (u : Fin 6) (i : Nat) (b : PlatformState) : Check :=
  fun k x y o => PC.protect (Quiet w e sig) k x y o ∧
    (SafeJournal (storesAt e (raiseSignal (sig k) x)) ∨ Written w e sig u i b (k+1) y)

theorem storing (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209a79) (ax : (view b).regs[0] = index u.val)
    (cl : (view b).regs[1].setWidth 8 = (MacLog.byte w u).toBitVec) :
    Resume.PlanCost e sig (Storing w e sig u i b) 1 i b (Written w e sig u i b) := by
  have guard := writable ax
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ Span e sig (PC.protect (Guarded w e sig)) i b k a ∧
      Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨pre,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,path,mt,fr⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have here : a.cpu.RIP = 0x209a79 := mt.pc.trans pc
    obtain ⟨c,o,wit,post,carry⟩ := Live.measure ha ip209a79 here (ip209a79.stable mt guard).1 clear
    have res := wit.resultFrom ip209a79 mt guard
    suffices done : Written w e sig u i b (k+1) c from
      ⟨c,o,wit.edge,⟨⟨.issue ip209a79 wit,by unfold PC.skip; rw [here]; decide⟩,.inr done⟩,
        done,carry⟩
    refine ⟨post,?_,res.regs,res.flags,?_,k,a,o,rfl,path,wit,?_,?_⟩
    · exact res.pc.trans (show b.cpu.RIP + 6 = 0x209a7f by rw [pc]; rfl)
    · have stable := stableResult ip209a79 wit mt guard fr
      change Frame _ (memStore b.cpu.external ((view b).ea (.base 0 (.d32 0x62a9cc)) 6)
        ((view b).regs[1].setWidth 8)) c.cpu.external at stable
      rw [toSlot ax,cl] at stable
      exact stable
    · change (view a).regs[0] = _
      rw [mt.regs,ax]
    · change (view a).regs[1].setWidth 8 = _
      rw [mt.regs,cl]
  · rintro k a _ _ ⟨ha,path,mt,fr⟩ go
    have here : a.cpu.RIP = 0x209a79 := mt.pc.trans pc
    have no : PC.skip a := by unfold PC.skip; rw [here]; decide
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ ip209a79.bytes.1) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (PC.protect (Guarded w e sig)) k a (k+2) c :=
      PC.detour trip.trip no ⟨.enter ha trip,.enter trip.trip.delivery⟩
        ⟨.leave trip,.leave trip.trip.restore⟩
    exact ⟨_,c,det.map (fun _ _ _ _ _ q => ⟨⟨q.1.1,q.2⟩,.inl q.1.2⟩),⟨ha.resume trip,
      path.trans det.span,mt.trans (Live.resumeMatches trip),fr.trans trip.trip.restore.frame⟩,
      trip.consumes⟩

theorem guardedPhase (pre : CopyPhase w e sig b₀ i n) (hw : valid w)
    (atI : traceWith e sig b₀ i = b) (idle : FlowCert.AdminIdle b.nic.dev)
    (path : Span e sig (PC.protect (Guarded w e sig)) i b j c) :
    traceWith e sig b₀ j = c ∧ c.nic.dev = b.nic.dev ∧ CopyPhase w e sig b₀ j n ∧
      ∀ l, i ≤ l → l < j → MacLog.Checks w e sig b₀ l := by
  obtain ⟨dev,admin⟩ := idle.quiet (w := w) (path.map (fun _ _ _ _ _ h => h.1))
  refine ⟨(path.traced atI pre.admin.covers).2.1,dev,?_⟩
  refine (admin.fold (fun k x => traceWith e sig b₀ k = x ∧ CopyPhase w e sig b₀ k n ∧
    ∀ l, i ≤ l → l < k → MacLog.Checks w e sig b₀ l)
    ⟨atI,pre,by intros; omega⟩ ?_).2
  rintro k x y o ⟨atK,old,checked⟩ edge ⟨step,cpu,ring⟩
  obtain ⟨_,post,obs⟩ := edge.actual atK old.admin.covers
  subst x y o
  obtain ⟨check,cur⟩ := old.cursor.keep hw (before_admin old.admin edge step)
    cpu.cpu cpu.protect cpu.skip.bytes cpu.skip.flag
  refine ⟨rfl,⟨cur,old.admin.edge edge step,old.prior.mono (Nat.le_succ _),old.unicast,
    old.kernel.succ (by rw [ring]; decide)⟩,?_⟩
  intro l lo hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact check
  · exact checked l lo lt

theorem Written.advance (out : Written w e sig u i b j c)
    (pre : CopyPhase w e sig b₀ i u.val) (hw : valid w)
    (atI : traceWith e sig b₀ i = b) (idle : FlowCert.AdminIdle b.nic.dev) :
    traceWith e sig b₀ j = c ∧ c.nic.dev = b.nic.dev ∧ CopyPhase w e sig b₀ j (u.val+1) ∧
      ∀ l, i ≤ l → l < j → MacLog.Checks w e sig b₀ l := by
  obtain ⟨k,a,o,rfl,path,wit,ax,cl⟩ := out.last
  obtain ⟨atK,dev,phase,checks⟩ := guardedPhase pre hw atI idle path
  obtain ⟨_,post,obs⟩ := wit.edge.actual atK phase.admin.covers
  have current : FlowCert.AdminIdle a.nic.dev := dev.symm ▸ idle
  have after := current.step wit.edge wit.tracked.quiet.2.2
  have ring : c.cpu.CPL = 0 := out.ready.cpu.core.priv
  have priv : c.cpu.CPL ≠ 3 := by rw [ring]; decide
  refine ⟨post,after.trans dev,?_⟩
  subst a c o
  obtain ⟨check,done⟩ := phase.store wit current.head current.free priv ax cl
  refine ⟨done,?_⟩
  intro l lo hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact check
  · exact checks l lo lt

end Kernel.Proofs.Direct.NicAdmin.Mac.Copy
