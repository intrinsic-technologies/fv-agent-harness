import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.ServiceElfOpsHttp
import Harness.Proofs.ServiceLaunchMachine

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Launch.Machine (erase_machine_precise textEnd pushFrameStep)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u root : X86.State σ} {i j n k : Nat} {x : Word}

abbrev CleanFrame (s : X86.State σ) (i : Nat) := Launch.Machine.Frame s i 2 []

omit [Separate σ] [StackModel σ] in
theorem cleanAt (p : CleanFrame s i) : At s i := ⟨p.mapped,p.ready,p.wide,p.rip⟩

structure Cleaned (s t : X86.State σ) (ret : Nat) (x : Word) (n : Nat) : Prop where
  walk : Walk s t
  frame : CleanFrame t ret
  rsp : stackPtr t = stackPtr s
  saved : Kept s t
  patch : ∃ b, Binary.Change s b ((stackPtr s).toNat-16) (stackPtr s).toNat ∧
    Binary.Change b t x.toNat (x.toNat+n)
  zeroed : Resident t.external x (List.replicate n 0)

omit [Separate σ] [StackModel σ] in
theorem Cleaned.move {y : Word} {m : Nat} (h : Cleaned s t i x n)
    (w : WritableRange s y m) : WritableRange t y m := by
  obtain ⟨_,a,b⟩ := h.patch
  exact (w.move a).move b

omit [Separate σ] [StackModel σ] in
theorem Cleaned.kept {y : Word} {bs : Bytes} (h : Cleaned s t i x n)
    (r : Resident s.external y bs)
    (bound : y.toNat + bs.length ≤ 2^64)
    (noStack : y.toNat + bs.length + 16 ≤ (stackPtr s).toNat ∨ (stackPtr s).toNat ≤ y.toNat)
    (noTarget : y.toNat + bs.length ≤ x.toNat ∨ x.toNat+n ≤ y.toNat) :
    Resident t.external y bs := by
  obtain ⟨_,a,b⟩ := h.patch
  intro off lt
  have pos : (bump y off).toNat = y.toNat + off := by
    rw [bump, BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [b.other _ (by omega),a.other _ (by omega)]
  exact r off lt

theorem eraseFrom (p : CleanFrame root i) (path : Path root s j)
    (sp : stackPtr s = stackPtr root) (saved : Kept root s)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n)
    (push : Pushed s t 0x18cc (pcAt k)) (limit : (pcAt k).toNat < 0x100100000)
    (room : WritableRange root x n) (cut : textEnd ≤ x.toNat)
    (apart : x.toNat + n + 16 ≤ (stackPtr root).toNat ∨ (stackPtr root).toNat ≤ x.toNat) :
    ∃ u, Cleaned root u k x n := by
  have q : CleanFrame s j :=
    ⟨path.mapped,path.wide,path.ready,path.ip,p.bank.same sp path.mem⟩
  obtain ⟨callee,d⟩ := pushFrameStep q push.step push.ready push.rip push.keep
    push.sp push.slot push.mem
  have dist : (stackPtr t).toNat + 8 = (stackPtr root).toNat := by rw [← sp]; exact d.rsp
  have ch := (Binary.Change.still path.mem).then d.delta
  obtain ⟨u,loop,ok,a,left,right⟩ := erase_machine_precise callee
    (Nat.lt_of_lt_of_le limit p.wide) (room.move ch) cut (by omega)
    ((push.keep 7 (by decide)).trans dst) (by rw [push.keep 6 (by decide),len])
  have after : stackPtr u = stackPtr root := ok.rsp.trans (d.one.trans sp)
  have m := callee.next (ok.change (lo := textEnd) (hi := (stackPtr t).toNat + x.toNat+n)
    (by decide) (by omega) cut (by omega)) (Nat.le_refl _)
  have pushed := Binary.store push.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
  have sp' := push.sp
  have delta : Binary.Change root a ((stackPtr root).toNat - 16) (stackPtr root).toNat :=
    ((Binary.Change.still path.mem).then
      (pushed.expand (by rw [← sp']; omega) (by rw [← sp']; change (stackPtr t).toNat+8 ≤ _; omega))).then
        (left.expand (by omega) (by omega))
  have bank : Bank u 2 [] := by
    refine ⟨?_,True.intro⟩
    rw [after]
    exact (p.bank.free.move delta).move right
  exact ⟨u,path.walk.join (d.path.join loop.path),
    ⟨m,p.wide,ok.ready,ok.rip.trans callee.bank.top,bank⟩,after,
    thenKept saved (thenKept (singleKept d.saved) ok.saved),⟨a,delta,right⟩,ok.zeroed⟩

abbrev inBuf : Word := 0x10016067c
abbrev lineBuf : Word := 0x100164690
def stackBuf (s : X86.State σ) : Word := gpr s 5 + (-0x5d0#64)

theorem eraseHeader (p : CleanFrame s 0x1b5f) (aligned : stackPtr s = stackBuf s)
    (space : WritableRange s (stackBuf s) 1408) :
    ∃ u, Cleaned s u 0x1b70 (stackBuf s) 1408 := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op1b5f h.wide) 0x1b66 7 (stackBuf s)
    (pinned1b5f h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op1b66 h.wide) 0x1b6b 6 1408
    (pinned1b66 h.wide) pa.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,ga]; rfl
  obtain ⟨v,call⟩ := pt.call sp p.bank.room 0x18cc 0x1b70 0xfffffd5c
    (pinned1b6b h.wide) rfl rfl (by decide)
  have keep : Kept s t := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gt,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  refine eraseFrom p pt sp keep (by rw [gt,ga]; rfl) (by rw [gt]; rfl)
    call (by decide) space ?_ ?_
  · rw [← aligned]
    exact Nat.le_trans (by decide : textEnd ≤ floor) p.bank.free.low
  · exact Or.inr (Nat.le_of_eq (congrArg BitVec.toNat aligned))

theorem eraseInput (p : CleanFrame s 0x1b70)
    (space : WritableRange s inBuf 16396) :
    ∃ u, Cleaned s u 0x1b81 inBuf 16396 := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op1b70 h.wide) 0x1b77 7 inBuf
    (pinned1b70 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op1b77 h.wide) 0x1b7c 6 16396
    (pinned1b77 h.wide) pa.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,ga]; rfl
  obtain ⟨v,call⟩ := pt.call sp p.bank.room 0x18cc 0x1b81 0xfffffd4b
    (pinned1b7c h.wide) rfl rfl (by decide)
  have keep : Kept s t := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gt,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  refine eraseFrom p pt sp keep (by rw [gt,ga]; rfl) (by rw [gt]; rfl)
    call (by decide) space ?_ ?_
  · decide
  · have lo : floor + 8 ≤ (stackPtr s).toNat := p.bank.free.1
    exact Or.inl (Nat.le_trans (by decide : inBuf.toNat + 16396 + 16 ≤ floor + 8) lo)

theorem eraseLine (p : CleanFrame s 0x1b81)
    (space : WritableRange s lineBuf 8193) :
    ∃ u, Cleaned s u 0x1b92 lineBuf 8193 := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op1b81 h.wide) 0x1b88 7 lineBuf
    (pinned1b81 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op1b88 h.wide) 0x1b8d 6 8193
    (pinned1b88 h.wide) pa.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,ga]; rfl
  obtain ⟨v,call⟩ := pt.call sp p.bank.room 0x18cc 0x1b92 0xfffffd3a
    (pinned1b8d h.wide) rfl rfl (by decide)
  have keep : Kept s t := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gt,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  refine eraseFrom p pt sp keep (by rw [gt,ga]; rfl) (by rw [gt]; rfl)
    call (by decide) space ?_ ?_
  · decide
  · have lo : floor + 8 ≤ (stackPtr s).toNat := p.bank.free.1
    exact Or.inl (Nat.le_trans (by decide : lineBuf.toNat + 8193 + 16 ≤ floor + 8) lo)

structure CleanExit (s v u : X86.State σ) : Prop where
  walk : Walk s v
  finish : Pushed v u 0x181f (pcAt 0x1b97)
  rsp : stackPtr v = stackPtr s
  saved : Kept s u
  header : Resident u.external (stackBuf s) (List.replicate 1408 0)
  input : Resident u.external inBuf (List.replicate 16396 0)
  line : Resident u.external lineBuf (List.replicate 8193 0)

theorem cleanupDetailed (p : CleanFrame s 0x1b5f) (aligned : stackPtr s = stackBuf s)
    (buf : WritableRange s (stackBuf s) 1408)
    (input : WritableRange s inBuf 16396) (line : WritableRange s lineBuf 8193) :
    ∃ a b v u, Cleaned s a 0x1b70 (stackBuf s) 1408 ∧
      Cleaned a b 0x1b81 inBuf 16396 ∧ Cleaned b v 0x1b92 lineBuf 8193 ∧
      CleanExit s v u := by
  obtain ⟨a,ha⟩ := eraseHeader p aligned buf
  obtain ⟨b,hb⟩ := eraseInput ha.frame (ha.move input)
  obtain ⟨v,hv⟩ := eraseLine hb.frame (hb.move (ha.move line))
  obtain ⟨u,call⟩ := (cleanAt hv.frame).call hv.frame.bank.room 0x181f 0x1b97
    0xfffffc88 (pinned1b92 p.wide) rfl rfl (by decide)
  have sp : stackPtr v = stackPtr s := hv.rsp.trans (hb.rsp.trans ha.rsp)
  have large := p.bank.free.low
  have room : (stackBuf s).toNat + (List.replicate 1408 (0 : UInt8)).length ≤ 2^64 := by
    rw [List.length_replicate]
    exact buf.bound
  have first := hb.kept ha.zeroed room
    (Or.inr (by rw [ha.rsp,aligned]; exact Nat.le_refl _))
    (Or.inr (by rw [← aligned]; exact Nat.le_trans (by decide : inBuf.toNat+16396 ≤ floor) large))
  have second := hv.kept first room
    (Or.inr (by rw [hb.rsp,ha.rsp,aligned]; exact Nat.le_refl _))
    (Or.inr (by rw [← aligned]; exact Nat.le_trans (by decide : lineBuf.toNat+8193 ≤ floor) large))
  have third := hv.kept hb.zeroed (by rw [List.length_replicate]; exact input.bound)
    (Or.inl (by rw [hb.rsp,ha.rsp,List.length_replicate]
                exact Nat.le_trans (by decide : inBuf.toNat+16396+16 ≤ floor) large))
    (Or.inl (by rw [List.length_replicate]; decide))
  have ch := saved_change hv.frame.bank call.mem
  refine ⟨a,b,v,u,ha,hb,hv,ha.walk.join (hb.walk.join hv.walk),call,sp,
    thenKept ha.saved (thenKept hb.saved (thenKept hv.saved (singleKept call.keep))),?_,
    ch.resident third (by rw [List.length_replicate]; decide) (by decide),
    ch.resident hv.zeroed (by rw [List.length_replicate]; decide) (by decide)⟩
  intro i hi
  have lt : i < 1408 := by rw [List.length_replicate] at hi; exact hi
  rw [ch.other _ (Or.inr (by rw [sp,aligned,buf.address lt]; omega))]
  exact second i hi

theorem cleanup (p : CleanFrame s 0x1b5f) (aligned : stackPtr s = stackBuf s)
    (buf : WritableRange s (stackBuf s) 1408)
    (input : WritableRange s inBuf 16396) (line : WritableRange s lineBuf 8193) :
    ∃ v u, CleanExit s v u := by
  obtain ⟨_,_,v,u,_,_,_,h⟩ := cleanupDetailed p aligned buf input line
  exact ⟨v,u,h⟩

omit [Separate σ] [StackModel σ] [DataModel σ] in
theorem CleanExit.path (h : CleanExit s t u) : Walk s u :=
  h.walk.join (walk_one h.finish.step)

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
