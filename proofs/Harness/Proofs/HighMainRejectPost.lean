import Harness.Proofs.HighMainRejectEraseCall
import Harness.Proofs.ProcessScrubProtectedErase

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (srcEnd textEnd dstEnd)
open Secure (globalEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s t : Slot.CPU} {x : Word} {n i j k : Nat}

section Scoped
attribute [local instance] SiteScope.noFill

private theorem eraseOther (body : EraseBody) (p : CleanFrame root i) (path : ProtectedPath root s j)
    (sp : stackPtr s = stackPtr root) (saved : Kept root s)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n)
    (push : Pushed s t 0x18cc (pcAt k)) (step : CertStep s t)
    (room : WritableRange root x n) (high : srcEnd + 16 ≤ (stackPtr root).toNat)
    (cut : textEnd ≤ x.toNat)
    (apart : x.toNat + n + 16 ≤ (stackPtr root).toNat ∨ (stackPtr root).toNat ≤ x.toNat)
    (safe : Code.apart x n) (other : x ≠ Code.access) (lo : 0x100160390 ≤ x.toNat)
    (positive : 0 < n := by decide) (limit : (pcAt k).toNat < 0x100100000 := by decide)
    (ret : SafeReturn (pcAt k) := by decide) (target : ProtectedOffset k := by decide) :
    ∃ u, Cleaned root u k x n ∧ ProtectedWalk root u := by
  obtain ⟨u,clean,loop,keep,site,arg⟩ := eraseFrom body p path sp saved dst len push
    limit ret target room positive cut high apart
  have guard : ProtectedTarget t := by
    unfold ProtectedTarget
    rw [site.ip,arg]
    exact ⟨by decide,by decide,fun _ => other⟩
  exact ⟨u,clean,path.safe.join (.cons step keep guard
    (_root_.Harness.Proofs.ProcessScrub.protectedErase loop safe lo))⟩

private theorem postHeader (body : EraseBody) (p : CleanFrame s 0x1b5f) (aligned : stackPtr s = stackBuf s)
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) (space : WritableRange s (stackBuf s) 1408) :
    ∃ u, Cleaned s u 0x1b70 (stackBuf s) 1408 ∧ ProtectedWalk s u := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b5f h.wide) 0x1b66 7 (stackBuf s)
    (pinned1b5f h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op1b66 h.wide) 0x1b6b 6 1408
    (pinned1b66 h.wide) pa.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,ga]; rfl
  obtain ⟨v,call⟩ := pt.forget.call sp p.bank.room 0x18cc 0x1b70 0xfffffd5c
    (pinned1b6b h.wide) rfl rfl (by decide)
  have keep : Kept s t := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gt,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  have slot : DataWritable t (pushAddr t) 8 := by
    have same : pushAddr t = pushAddr s := congrArg (fun w : Word => w - 8) sp
    rw [same]
    exact p.bank.room.of_external_eq pt.mem
  have step := CertStep.ofStep pt.toAt (op1b6b h.wide) ⟨pt.ip,slot⟩
    (pinned1b6b h.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine eraseOther body p pt sp keep (by rw [gt,ga]; rfl) (by rw [gt]; rfl)
    call step space high ?_ ?_ ?_ ?_ ?_
  · rw [← aligned]
    exact Nat.le_trans (by decide : textEnd ≤ floor) p.bank.free.low
  · exact Or.inr (Nat.le_of_eq (congrArg BitVec.toNat aligned))
  · refine ⟨space.bound,.inr ?_,.inr ?_⟩ <;> rw [← aligned] <;>
      exact Nat.le_trans (by decide) high
  · intro eq
    have below : Code.access.toNat < srcEnd + 16 := by decide
    rw [aligned,eq] at high
    exact Nat.not_lt_of_ge high below
  · rw [← aligned]
    exact Nat.le_trans (by decide) high

private theorem postInput (body : EraseBody) (p : CleanFrame s 0x1b70)
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) (space : WritableRange s inBuf 16396) :
    ∃ u, Cleaned s u 0x1b81 inBuf 16396 ∧ ProtectedWalk s u := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b70 h.wide) 0x1b77 7 inBuf
    (pinned1b70 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op1b77 h.wide) 0x1b7c 6 16396
    (pinned1b77 h.wide) pa.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,ga]; rfl
  obtain ⟨v,call⟩ := pt.forget.call sp p.bank.room 0x18cc 0x1b81 0xfffffd4b
    (pinned1b7c h.wide) rfl rfl (by decide)
  have keep : Kept s t := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gt,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  have slot : DataWritable t (pushAddr t) 8 := by
    have same : pushAddr t = pushAddr s := congrArg (fun w : Word => w - 8) sp
    rw [same]
    exact p.bank.room.of_external_eq pt.mem
  have step := CertStep.ofStep pt.toAt (op1b7c h.wide) ⟨pt.ip,slot⟩
    (pinned1b7c h.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine eraseOther body p pt sp keep (by rw [gt,ga]; rfl) (by rw [gt]; rfl)
    call step space high ?_ ?_ ?_ ?_ ?_
  · decide
  · exact .inl (Nat.le_trans (by decide) high)
  · unfold Code.apart
    decide
  · decide
  · decide

private theorem postLine (body : EraseBody) (p : CleanFrame s 0x1b81)
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) (space : WritableRange s lineBuf 8193) :
    ∃ u, Cleaned s u 0x1b92 lineBuf 8193 ∧ ProtectedWalk s u := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b81 h.wide) 0x1b88 7 lineBuf
    (pinned1b81 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op1b88 h.wide) 0x1b8d 6 8193
    (pinned1b88 h.wide) pa.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,ga]; rfl
  obtain ⟨v,call⟩ := pt.forget.call sp p.bank.room 0x18cc 0x1b92 0xfffffd3a
    (pinned1b8d h.wide) rfl rfl (by decide)
  have keep : Kept s t := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gt,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  have slot : DataWritable t (pushAddr t) 8 := by
    have same : pushAddr t = pushAddr s := congrArg (fun w : Word => w - 8) sp
    rw [same]
    exact p.bank.room.of_external_eq pt.mem
  have step := CertStep.ofStep pt.toAt (op1b8d h.wide) ⟨pt.ip,slot⟩
    (pinned1b8d h.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine eraseOther body p pt sp keep (by rw [gt,ga]; rfl) (by rw [gt]; rfl)
    call step space high ?_ ?_ ?_ ?_ ?_
  · decide
  · exact .inl (Nat.le_trans (by decide) high)
  · unfold Code.apart
    decide
  · decide
  · decide

private theorem postDetailed (body : EraseBody) (high : srcEnd + 16 ≤ (stackPtr s).toNat) (p : CleanFrame s 0x1b5f) (aligned : stackPtr s = stackBuf s)
    (buf : WritableRange s (stackBuf s) 1408)
    (input : WritableRange s inBuf 16396) (line : WritableRange s lineBuf 8193) :
    ∃ a b v u, Cleaned s a 0x1b70 (stackBuf s) 1408 ∧
      Cleaned a b 0x1b81 inBuf 16396 ∧ Cleaned b v 0x1b92 lineBuf 8193 ∧
      CleanExit s v u ∧ ProtectedWalk s u := by
  obtain ⟨a,ha,wa⟩ := postHeader body p aligned high buf
  obtain ⟨b,hb,wb⟩ := postInput body ha.frame (by rw [ha.rsp]; exact high) (ha.move input)
  obtain ⟨v,hv,wv⟩ := postLine body hb.frame (by rw [hb.rsp,ha.rsp]; exact high) (hb.move (ha.move line))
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
  have step := CertStep.ofStep (cleanAt hv.frame) (op1b92 p.wide)
    ⟨hv.frame.rip,hv.frame.bank.room⟩ (pinned1b92 p.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  have guard : ProtectedTarget u := by
    unfold ProtectedTarget
    rw [call.rip]
    exact ⟨by decide,by decide,fun eq => False.elim ((by decide : pcAt 0x181f ≠ pcAt 0x18cc) eq)⟩
  have pushed := Binary.store call.mem (Nat.le_trans hv.frame.bank.room.low MemoryLayout.limit_le)
  have above : srcEnd ≤ (pushAddr v).toNat := by
    rw [pushAddr, sp, BitVec.toNat_sub_of_le]
    · change srcEnd ≤ (stackPtr s).toNat - 8
      omega
    · change 8 ≤ (stackPtr s).toNat
      exact Nat.le_trans (by decide) high
  have walk := wa.join (wb.join (wv.join (ProtectedWalk.one step (ProtectedWrite.stack pushed above) guard)))
  refine ⟨a,b,v,u,ha,hb,hv,⟨ha.walk.join (hb.walk.join hv.walk),call,sp,
    thenKept ha.saved (thenKept hb.saved (thenKept hv.saved (singleKept call.keep))),?_,
    ch.resident third (by rw [List.length_replicate]; decide) (by decide),
    ch.resident hv.zeroed (by rw [List.length_replicate]; decide) (by decide)⟩,walk⟩
  intro i hi
  have lt : i < 1408 := by rw [List.length_replicate] at hi; exact hi
  rw [ch.other _ (Or.inr (by rw [sp,aligned,buf.address lt]; omega))]
  exact second i hi

theorem protectedPostErases (body : EraseBody) : ProtectedPostErases := by
  intro s p
  have q := p.point
  have high := q.high
  have begin_ : CleanFrame s 0x1b5f :=
    ⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free.fewer (by decide),trivial⟩
  obtain ⟨a,b,v,u,ha,hb,hv,h,walk⟩ :=
    postDetailed body (Nat.le_trans (by decide) high) begin_ p.aligned p.header p.input p.line
  have first : ErasePatch s a ((stackPtr s).toNat + 1408) := by
    apply ha.effect (by omega) (by omega)
    · rw [← p.aligned]
      exact Nat.le_trans (by decide : inBuf.toNat ≤ globalEnd) q.top
    · rw [← p.aligned]; exact Nat.le_refl _
    · exact Or.inr (by rw [← p.aligned]; exact q.top)
  have second : ErasePatch a b ((stackPtr s).toNat + 1408) := by
    apply hb.effect (by rw [ha.rsp]; omega) (by rw [ha.rsp]; omega) (Nat.le_refl _)
    · exact Nat.le_trans (by decide : inBuf.toNat + 16396 ≤ globalEnd) (by omega)
    · left; decide
  have third : ErasePatch b v ((stackPtr s).toNat + 1408) := by
    apply hv.effect (by rw [hb.rsp,ha.rsp]; omega) (by rw [hb.rsp,ha.rsp]; omega) (by decide)
    · exact Nat.le_trans (by decide : lineBuf.toNat + 8193 ≤ globalEnd) (by omega)
    · left; decide
  have patch := (first.join second).join third
  have before : Secure.Point v 0x1b92 10 [] :=
    ⟨⟨hv.frame.mapped,hv.frame.wide,hv.frame.ready,hv.frame.rip,
      by rw [h.rsp]; exact q.bank.free.move patch.change,trivial⟩,
      by rw [h.rsp]; exact high,q.acc.next patch.change⟩
  obtain ⟨point,_,_,distance⟩ := before.push h.finish
  rw [h.rsp] at distance
  have ch := Binary.store h.finish.mem (Nat.le_trans before.bank.room.low MemoryLayout.limit_le)
  rw [← h.finish.sp] at ch
  have large : inBuf.toNat ≤ (stackPtr u).toNat :=
    Nat.le_trans (by decide : inBuf.toNat ≤ globalEnd) point.top
  refine ⟨v,u,⟨h,point,distance,patch.join ⟨ch.expand large (by omega),?_,Fixed.stack ch point.top⟩⟩,walk⟩
  intro a ha
  have away : 0x1013e7db0 ≤ (stackPtr u).toNat :=
    Nat.le_trans (by decide : 0x1013e7db0 ≤ globalEnd) point.top
  exact ch.other _ (.inl (Nat.lt_of_lt_of_le ha.2 away))

end Scoped

theorem postErases (protectedPost : ProtectedPostErases) : PostErases := by
  intro s p
  obtain ⟨v,u,done,path⟩ := protectedPost p
  exact ⟨v,u,done,(CleanProtectedWalk.forget path).walk⟩

theorem postErasesAtTrace : ProtectedPostErases :=
  protectedPostErases eraseBodyNoFill

theorem postErasesAtCut : PostErases :=
  postErases postErasesAtTrace

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
