import Harness.Proofs.HighMainRejectLeave
import Harness.Proofs.HighMainCallsSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (srcEnd textEnd)
open Code (access accessSize Port ClearPage arenaMove arenaAddress)
open Code.Failure (Stack Pending)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t o : Slot.CPU} {ra : Word}

theorem startFailureWrite (h : At s 0x4c33) :
    ∃ t, ProtectedPath s t Port.failure.top ∧ Port.failure.ready t ∧ Port.failure.used t = 0 ∧
      gpr t = setReg (setReg (gpr s) 8 0) 7 1 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4c33 h.wide) 0x4c36 8 ((dword s 8 ^^^ dword s 8).setWidth 64)
    (pinned4c33 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op4c36 h.wide) 0x4c3b 7 1
    (pinned4c36 h.wide) pa.ip rfl rfl
  rw [ga,BitVec.xor_self] at gt
  exact ⟨t,pt,by change gpr t 7 = 1; rw [gt]; rfl,by rw [Port.used,dword,gt]; rfl,gt⟩

private theorem delta (x : Word) {n : Nat} (h : n ≤ x.toNat) :
    (x + -BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [←BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · apply BitVec.le_def.mpr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact h

private theorem pendingData (st : Stack o t ra) (zero : Port.failure.used t = 0)
    (keep : Resident t.external (pushAddr o + (-8#64)) Code.Failure.bytes) :
    Resident t.external (bump (Port.failure.base t) (Port.failure.used t))
      (Code.Failure.bytes.drop (Port.failure.used t)) := by
  rw [zero,bump_zero,List.drop_zero]
  change Resident t.external (gpr t 5 + (-8#64)) Code.Failure.bytes
  rw [st.bp]; exact keep

private theorem prepare (body : EraseBody) (frame : ProtectedFrame) (h : Saved s 0x4c0f 5 [ra])
    (high : srcEnd + 32 ≤ (pushAddr s).toNat)
    (space : WritableRange s access accessSize)
    (last : DataWritable s (pushAddr s + (-4#64)) 1)
    (tag : DataWritable s (pushAddr s + (-8#64)) 4) :
    ∃ t, AccessWipe s t ∧ At t Port.failure.top ∧ Pending s t ra ∧
      Port.failure.ready t ∧ Port.failure.used t = 0 ∧
      Binary.Change s t 0 (stackPtr s).toNat ∧
      (∀ x : Word, (x.toNat < access.toNat ∨ access.toNat + accessSize ≤ x.toNat) →
        x.toNat < 0x103ef1000 →
        0x103ef1000 + 32 ≤ (pushAddr s).toNat →
        PhysicalMemory.read t.external x = PhysicalMemory.read s.external x) := by
  have above : access.toNat + accessSize + 32 ≤ (pushAddr s).toNat :=
    Nat.le_trans (by decide) high
  obtain ⟨a,path,pa,sa,change⟩ := frame.failurePrologue h above (by omega)
  have d4 := delta (pushAddr s) (n := 4) (by omega)
  have d8 := delta (pushAddr s) (n := 8) (by omega)
  obtain ⟨b,hb,wb,eb⟩ := frame.failureLast (cleanAt pa) (by rw [sa.bp]; exact change.write last)
    (by rw [sa.bp]; omega)
  rw [sa.bp] at wb
  have sb := sa.store wb (by change (pushAddr s + (-4#64)).toNat + 1 ≤ _; omega)
  obtain ⟨c,hc,wc,ec⟩ := frame.failureTag hb (by rw [sb.bp]; exact wb.change.write (change.write tag))
    (by rw [sb.bp]; omega)
  rw [sb.bp] at wc
  have sc := sb.store wc (by change (pushAddr s + (-8#64)).toNat + 4 ≤ _; omega)
  have data : Resident c.external (pushAddr s + (-8#64)) Code.Failure.bytes := by
    have head : Resident c.external (pushAddr s + (-8#64)) [0x12,0,0,0] :=
      wc.bytes (by decide) rfl (by decide)
    have tail : Resident b.external (pushAddr s + (-4#64)) [0] :=
      wb.bytes (by decide) rfl (by decide)
    apply head.append (b := [0])
    rw [bump,BitVec.add_assoc,show -8#64 + BitVec.ofNat 64 ([0x12,0,0,0] : Bytes).length = -4#64 by rfl]
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [bump_zero,wc.change.other _ (Or.inr (by
      change (pushAddr s + (-8#64)).toNat + 4 ≤ _
      omega))]
    simpa only [bump_zero] using tail 0 hi
  have sp : stackPtr c = stackPtr a := congrFun (wc.regs.trans wb.regs) 4
  have pc : CleanFrame c 0x4c22 := by
    refine ⟨hc.mapped,hc.wide,hc.ready,hc.ip,?_,True.intro⟩
    rw [sp]
    exact (pa.bank.free.move wb.change).move wc.change
  have dist := sc.dist
  obtain ⟨d,clean,wipe⟩ := failureErase body pc (((space.move change).move wb.change).move wc.change) (by omega)
  have sd := sc.clean clean
  have len : Code.Failure.bytes.length = 5 := rfl
  have keep := clean.kept data (by omega) (.inr (by omega)) (.inr (by omega))
  obtain ⟨t,pt,ready,zero,regs⟩ := startFailureWrite (cleanAt clean.frame)
  have st : Stack s t ra := by
    apply sd.move (Binary.Change.still (lo := 0) (hi := 0) pt.mem) (Nat.zero_le _)
    · change gpr t 4 = _; rw [regs]; rfl
    · intro r hr
      have off := (show ∀ r ∈ preserved, r ≠ 7 ∧ r ≠ 8 by decide) r hr
      rw [regs,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]
  have scratch : KeepsScratch s c := by
    intro hs
    have lo : 0x100166691 ≤ srcEnd := by decide
    exact ((hs.move change (by omega)).move wb.change (by omega)).move wc.change (by omega)
  have accessPath := (wipe.prepend (path.join (eb.join ec)) scratch).append pt.safe (.same pt.mem)
  refine ⟨t,accessPath,pt.toAt,⟨st,?_,by rw [zero]; decide,?_⟩,ready,zero,?_,?_⟩
  · rw [pt.mem]; exact clean.zeroed
  · apply pendingData st zero
    rw [pt.mem]; exact keep
  · have push : (pushAddr s).toNat = (stackPtr s).toNat - 8 := by
      have bound := h.bank.free.1
      rw [pushAddr,BitVec.toNat_sub_of_le]
      · rfl
      · change 8 ≤ (stackPtr s).toNat
        exact Nat.le_trans (by decide) bound
    obtain ⟨_,left,right⟩ := clean.patch
    have upper : (pushAddr s).toNat ≤ (stackPtr s).toNat := by omega
    exact ((((change.expand (Nat.zero_le _) (Nat.le_refl _)).then
      (wb.change.expand (Nat.zero_le _) (by omega))).then
      (wc.change.expand (Nat.zero_le _) (by omega))).then
      (left.expand (Nat.zero_le _) (by omega))).then
      ((right.expand (Nat.zero_le _) (by omega)).then (.still pt.mem))
  · intro x l r bound
    obtain ⟨_,left,right⟩ := clean.patch
    rw [pt.mem,right.other _ l,
      left.other _ (.inl (by omega)),wc.change.other _ (.inl (by omega)),
      wb.change.other _ (.inl (by omega)),change.other _ (.inl (by omega))]

theorem protectedFailureStart (body : EraseBody) (frame : ProtectedFrame) :
    ProtectedFailureStart := by
  intro root origin o key book ret h call keep back
  have dist := call.distance
  have stack := h.stack
  have push : (pushAddr o).toNat = (stackPtr o).toNat - 8 :=
    History.Machine.Space.push (n := 8) (by unfold History.Machine.Space; omega) (Nat.le_refl _)
  have high : 0x103ef1000 + 32 ≤ (pushAddr o).toNat := by omega
  have slots (n k : Nat) (off : k ≤ n ∧ n ≤ 8) :
      DataWritable o (pushAddr o + -BitVec.ofNat 64 n) k := by
    apply call.delta.write
    apply h.history.layout.write
    right
    rw [←BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.le_def.mpr; rw [BitVec.toNat_ofNat]; omega
  obtain ⟨s,path,here,pending,ready,zero,ch,stable⟩ :=
    prepare body frame call.frame high (h.erase.move call.delta)
      (slots 4 1 (by decide)) (slots 8 4 (by decide))
  have page : ClearPage o := ClearPage.move h.keyHeld.page
    (fun _ _ r => call.delta.other _ (.inl (by omega)))
  have cold := arenaMove call.delta (by omega) (h.staticData.arena h.cold)
  have arena : Secure.ZeroArena s.external := by
    intro i lt
    have addr := arenaAddress lt
    rw [stable _ (.inl (Nat.lt_of_lt_of_le addr (by decide)))
      (Nat.lt_of_lt_of_le addr (by decide)) high]
    exact cold _ lt
  exact ⟨s,path,⟨⟨h.base,h.erase,back,call,keep,pending,
    (call.delta.expand (Nat.zero_le _) (Nat.le_refl _)).then (ch.expand (Nat.le_refl _) (by omega)),
    page.move (fun x l r => stable x (.inr (Nat.le_trans (by decide) l)) r high),high,arena⟩,here,ready,by rw [zero]; decide⟩,zero⟩

theorem rejectStart (calls : Calls) (beginWrite : ProtectedFailureStart) : RejectStart := by
  intro root s key h
  obtain ⟨_,ctx,here,status⟩ := h
  obtain ⟨o,path,call,keep⟩ := calls.rejectCall (n := 5) (ctx.base.saved here (by decide))
  obtain ⟨t,wipe,send,zero⟩ := beginWrite ctx call keep (.inl ⟨rfl,status⟩)
  exact ⟨o,t,path.join wipe.cert,send,zero⟩

theorem invalidStart (calls : Calls) (beginWrite : ProtectedFailureStart) : InvalidStart := by
  intro root s key book ctx here
  obtain ⟨o,path,call,keep⟩ := calls.invalidCall (n := 5) (ctx.base.saved here (by decide))
  obtain ⟨t,wipe,send,zero⟩ := beginWrite ctx call keep (.inr rfl)
  exact ⟨o,t,path.join wipe.cert,send,zero⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
