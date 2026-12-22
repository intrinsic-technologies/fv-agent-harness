import Harness.Proofs.ProcessCoreTransferSpec
import Harness.Proofs.ProcessCorePerms

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore.Transfer
open X86 X86.Machine X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Controller JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {origin s t u : CPU} {i j : Nat} {v : Word}

structure Saved (origin s : CPU) : Prop where
  first : s.RIP = pc 0 → s = origin
  last : s.RIP = pc 0x7b → stackTop s = stackTop origin
  inner : s.RIP ≠ pc 0 → s.RIP ≠ pc 0x7b → s.RIP ≠ stackTop origin →
    stackPtr s = pushAddr origin ∧ memLoad s.external (stackPtr origin) 64 = stackTop origin

theorem Saved.start (h : origin.RIP = pc 0) : Saved origin origin :=
  ⟨fun _ => rfl,fun _ => rfl,fun ne => (ne h).elim⟩

private theorem inside (ip : s.RIP = pc i)
    (sp : stackPtr s = pushAddr origin)
    (keep : memLoad s.external (stackPtr origin) 64 = stackTop origin)
    (away : pc i ≠ pc 0 ∧ pc i ≠ pc 0x7b := by decide) : Saved origin s :=
  ⟨fun same => (away.1 (ip.symm.trans same)).elim,
    fun same => (away.2 (ip.symm.trans same)).elim,fun _ _ _ => ⟨sp,keep⟩⟩

theorem Saved.resumed {d : Harness.Pipe} (h : CoreTransfer.Frame origin s)
    (ip : s.RIP = pc (sysOff d + 2)) : Saved origin s :=
  inside ip h.rsp h.ra (by cases d <;> decide)

structure Advanced (origin s t : CPU) (i : Nat) : Prop where
  ready : ReadyToStep t
  saved : Saved origin t
  access : Compiled.Access (0xb00 + i) s
  flags : Compiled.Covers (Compiled.outgoing (0xb00 + i)) (Compiled.incoming t.RIP)

private theorem regular (caller : CoreTransfer.Caller origin) (saved : Saved origin s)
    (step : Internal s t) (atSite : Here s i) (move : CoreTransfer.Next s u j)
    (sp : stackPtr u = stackPtr s)
    (src : pc i ≠ pc 0 ∧ pc i ≠ pc 0x7b := by decide)
    (dst : pc j ≠ pc 0 ∧ pc j ≠ pc 0x7b := by first | decide | split <;> decide)
    (empty : Compiled.operandAt (0xb00 + i) s = none := by kernel_rfl)
    (flow : Compiled.Covers (Compiled.outgoing (0xb00 + i)) (Compiled.incoming (pc j)) := by
      unfold JobChannel.Controller.Compiled.Covers
      first | split <;> kernel_rfl | kernel_rfl) :
    Advanced origin s t i := by
  have eq := deterministic step.step move.step.step
  subst t
  obtain ⟨rsp,ra⟩ := saved.inner (by rw [atSite.ip]; exact src.1)
    (by rw [atSite.ip]; exact src.2) (internalSafe caller step).2
  exact ⟨move.atNext.ready,inside move.atNext.ip (sp.trans rsp) (by rw [move.mem]; exact ra) dst,
    .empty empty,by rw [move.atNext.ip]; exact flow⟩

private theorem entry (bank : JobChannel.Broker.Linked.Binary.Bank origin 1 [v]) (saved : Saved origin s)
    (step : Internal s t) (h : Here s 0) : Advanced origin s t 0 := by
  have eq := saved.first h.ip
  subst origin
  have ok : PushOpcode 0x55 := by unfold PushOpcode; decide
  have pre : DataPushPre (pc 0) s := ⟨h.ip,bank.room⟩
  have text := h.part [0x55] rfl
  obtain ⟨u,go,ready,e⟩ := push_r64_effect_step_data (pc 0) 0x55 ok s h.ready text pre
  have eq := deterministic step.step go
  subst u
  have m := push_r64_effect_exact_data (pc 0) 0x55 ok s h.ready text pre t step.step
  rw [pushR64Effect,pushEffect_applyWrites_external] at m
  change t.external = memStore s.external (pushAddr s) (gpr s 5) at m
  have after := spillChange bank m
  have ip : t.RIP = pc 1 := e.rip
  exact ⟨ready,inside ip e.writes.1 (after.above (Nat.le_refl _) bank.used.1),
    .write bank.room (by kernel_rfl),by rw [ip]; unfold Compiled.Covers; kernel_rfl⟩

private theorem readable (word : StackWord s (stackPtr s)) (off : Nat)
    (eq : Compiled.operandAt off s = some (stackPtr s,8)) :
    Compiled.Access off s ∧ DataReadable s (stackPtr s) 8 := by
  have access : Compiled.Access off s := by
    intro a n he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans eq))
    exact word.2
  exact ⟨access,(access.perms eq (by decide) (by decide)).1⟩

private theorem pop (caller : CoreTransfer.Caller origin) (saved : Saved origin s)
    (step : Internal s t) (h : Here s 0x7a) (stack : StackUse s 0x7a) :
    Advanced origin s t 0x7a := by
  obtain ⟨access,load⟩ := readable (stack.2.1 (.inl rfl)) 0xb7a (by kernel_rfl)
  obtain ⟨rsp,ra⟩ := saved.inner (by rw [h.ip]; decide) (by rw [h.ip]; decide)
    (internalSafe caller step).2
  have ok : PopOpcode 0x5d := by unfold PopOpcode; decide
  have pre : DataPopPre (pc 0x7a) s := ⟨h.ip,load⟩
  have text := h.part [0x5d] rfl
  obtain ⟨u,go,ready,e⟩ := pop_r64_effect_step_data (pc 0x7a) 0x5d ok (by decide) s h.ready text pre
  have eq := deterministic step.step go
  subst u
  have mem : t.external = s.external :=
    pop_r64_effect_exact_data (pc 0x7a) 0x5d ok s h.ready text pre t step.step
  have ip : t.RIP = pc 0x7b := e.rip
  have sp : stackPtr t = stackPtr s + 8 := e.writes.2
  have top : stackTop t = stackTop origin := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [mem,sp,rsp,pushAddr,BitVec.sub_add_cancel,ra]
  exact ⟨ready,⟨fun eq => ((show pc 0x7b ≠ pc 0 by decide) (ip.symm.trans eq)).elim,
    fun _ => top,fun _ ne => (ne ip).elim⟩,access,by rw [ip]; unfold Compiled.Covers; kernel_rfl⟩

private theorem leave (caller : CoreTransfer.Caller origin) (saved : Saved origin s)
    (dead : Compiled.incoming (stackTop origin) = 0)
    (step : Internal s t) (h : Here s 0x7b) (stack : StackUse s 0x7b) :
    Advanced origin s t 0x7b := by
  obtain ⟨access,load⟩ := readable (stack.2.1 (.inr rfl)) 0xb7b (by kernel_rfl)
  have pre : DataRetPre (pc 0x7b) s := ⟨⟨h.ip,load⟩,stack.2.2 rfl⟩
  obtain ⟨u,go,ready,e⟩ := ret_effect_step_data (pc 0x7b) s h.ready (h.part [0xc3] rfl) pre
  have eq := deterministic step.step go
  subst u
  have ip : t.RIP = stackTop origin := e.rip.trans (saved.last h.ip)
  exact ⟨ready,⟨fun eq => (caller.1 0 (by decide) (eq.symm.trans ip)).elim,
    fun eq => (caller.1 0x7b (by decide) (eq.symm.trans ip)).elim,fun _ _ ne => (ne ip).elim⟩,
    access,by rw [ip,dead]; exact .empty _⟩

theorem advance_site (caller : CoreTransfer.Caller origin) (bank : JobChannel.Broker.Linked.Binary.Bank origin 1 [v])
    (dead : Compiled.incoming (stackTop origin) = 0) (saved : Saved origin s)
    (step : Internal s t) (mem : i ∈ internalSites) (h : Here s i) (stack : StackUse s i) :
    Advanced origin s t i := by
  simp only [internalSites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry bank saved step h
  · obtain ⟨u,e⟩ := CoreTransfer.setBP h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.remaining h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.saveFd h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.cleanFd h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.direction h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.reset h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.enterLoop h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.startRead h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.positiveTest h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.storeNonpositive h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.limitTest h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.storeExcess h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.combine h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.copyCount h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.checkedCount h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.resetDelta h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.checkedDelta h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.reduceCount h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.advance h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.testError h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.branchOnError h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e,_⟩ := CoreTransfer.testEmpty h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.branchOnEmpty h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e,_⟩ := CoreTransfer.testChunk h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e,_⟩ := CoreTransfer.maximum h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.capCount h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e,_⟩ := CoreTransfer.testRead h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.branchOnRead h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.startWrite h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.afterWrite h
    exact regular caller saved step h e.toNext (e.keep 4)
  · obtain ⟨u,e⟩ := CoreTransfer.ioError h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · obtain ⟨u,e⟩ := CoreTransfer.finishCode h
    exact regular caller saved step h e.toNext (e.keep 4 (by decide))
  · exact pop caller saved step h stack
  · exact leave caller saved dead step h stack

end JobChannel.HTTPS.Agent.ProcessCore.Transfer
