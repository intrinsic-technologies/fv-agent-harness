import Harness.Proofs.ProcessResultPumpFrame
import Harness.Proofs.ProcessResultPumpClamp
import Harness.Proofs.ProcessResultPumpBranches
import Harness.Proofs.ToolsSharedLib

set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

open ToolsEffects (body1c35 body1c35Found)
variable {s t u origin : CPU}

open ToolsArgs (memcpyCode memcpyFound memcpy_ret_traced)
variable {a : Tools.Action} {f : Frame} {pid : Int} {xs bs : Bytes}

private theorem parserRoute {s t : CPU} (p : ToolsArgs.ParserRoute s t) :
    ProcessTools.Path ProcessTools.OffGate s t := by
  induction p with
  | nil => exact .nil _
  | @cons s _ _ lt step _ ih =>
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [eq] at lt
      exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat < 0x1000018d9) lt
    · intro eq
      rw [eq] at lt
      exact (by decide : ¬ ToolIO.dispatchPC.toNat < 0x1000018d9) lt

private theorem destination (h : AtLoop a s t 0x1cf5 pid xs) (entry : Entry s f a)
    (push : ToolsTrace.Pushed t u 0xef0 (pcAt 0x1cfa))
    (target : gpr t 7 = 0x100042350 + gpr t 3)
    (fits : xs.length + bs.length ≤ ResultIO.captureLimit) :
    gpr u 7 = bump 0x100042350 xs.length ∧
    (gpr u 7).toNat = 0x100042350 + xs.length ∧ Dest u bs.length := by
  have lim := h.space entry
  unfold StackRoom at lim
  have top : (stackPtr u).toNat = (stackPtr t).toNat - 8 := by
    rw [push.sp,pushAddr,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have start : gpr u 7 = bump 0x100042350 xs.length := by
    rw [push.keep 7 (by decide),target,bump,← h.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have small : xs.length + bs.length ≤ 16256 := fits
  have base : (0x100042350 : Word).toNat = 0x100042350 := rfl
  have eq : (gpr u 7).toNat = 0x100042350 + xs.length := by
    rw [start,bump_nat _ _ (by omega),base]
  exact ⟨start,eq,.inl (by omega),by omega,.inl (by omega)⟩

theorem AtLoop.copy (h : AtLoop a s t 0x1cf5 pid xs) (entry : Entry s f a)
    (target : gpr t 7 = 0x100042350 + gpr t 3)
    (fromIO : gpr t 6 = 0x100040350) (len : (gpr t 2).toNat = bs.length)
    (size : bs.length ≤ 4096) (fits : xs.length + bs.length ≤ ResultIO.captureLimit)
    (data : Resident t.external 0x100040350 bs) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ AtLoop a s u 0x1cfa pid xs ∧ gpr u 13 = gpr t 13 ∧
      Resident u.external 0x100042350 (xs ++ bs) := by
  have lim := h.space entry
  have low : 0x103ef0408 ≤ (stackPtr t).toNat := by rw [h.sp]; exact entry.low
  unfold StackRoom at lim
  have room : ToolsShared.Room t := by unfold ToolsShared.Room; omega
  have addr := room.push
  obtain ⟨z,push⟩ := call1cf5 h.site (h.buf.image.write (.inr (by omega)))
  obtain ⟨dst,eq,dest⟩ := destination h entry push target fits
  have top : stackTop z = pcAt 0x1cfa := by
    change memLoad z.external (stackPtr z) 64 = _
    rw [push.sp,push.slot]
  have space : ToolsShared.Room z := by rw [ToolsShared.Room,push.sp]; omega
  have first : Changed t.external z.external (SpanAt (pushAddr t) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have stack : Changed t.external (ToolsArgs.libSpill z) (Spills t 2) := by
    have prev := space.push
    rw [push.sp] at prev
    refine (first.widen ?_).trans ((spill space).widen ?_) <;>
      unfold SpanAt Spills <;> intros <;> omega
  have loaded := first.live h.buf.image
  have start : Binary.Site memcpyCode z 0xef0 :=
    ⟨push.ready,push.rip,wide,loaded.code memcpyFound⟩
  have layout := writeLayout space loaded (by rw [top]; decide) memcpyFound dest
  have src := (push.keep 6 (by decide)).trans fromIO
  have base : (0x100040350 : Word).toNat = 0x100040350 := rfl
  have input := copyInput space loaded dest
    (by rw [src]; exact stack.bytes data (by omega) (by unfold Spills; intros; omega))
    (.inl (by rw [src]; omega)) (.inl (by rw [src]; omega))
  have cnt : gpr z 2 = BitVec.ofNat 64 bs.length := by
    rw [push.keep 2 (by decide),← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨u,res⟩ := memcpy_ret_traced start layout input cnt (by omega)
  have ip := res.rip.trans top
  have path := parserRoute (ToolsArgs.ParserRoute.ofFlow (res.path.resume (by rw [ip]; exact push.resume)))
  have off : ProcessTools.OffGate t := by rw [ProcessTools.OffGate,h.ip]; decide
  have sp : stackPtr u = stackPtr t := by
    rw [res.sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  have kept (d : Reg) (live : d ∈ preserved) : gpr u d = gpr t d := by
    have ne : ∀ x ∈ preserved, x ≠ 4 := by decide
    rw [res.saved d live,push.keep d (by simpa using ne d live)]
  have small : xs.length + bs.length ≤ 16256 := fits
  have delta : Changed t.external u.external (scratch t xs) := by
    rw [res.mem]
    refine (stack.widen ?_).trans ((prefixChange dest _ (Nat.le_refl _)).widen ?_)
    · unfold Spills scratch; intros; omega
    · unfold SpanAt scratch; intros; omega
  have old := h.retain delta
  refine ⟨u,.cons off push.trace path,h.move entry res.ready ip delta sp (kept 5 (by decide))
    (kept 14 (by decide)) (kept 12 (by decide)) (kept 15 (by decide))
    (by rw [kept 3 (by decide),h.count]) h.bound old,kept 13 (by decide),old.append ?_⟩
  rw [res.mem,← dst]
  exact fullBytes space loaded dest

theorem AtLoop.consume (h : AtLoop a s t 0x1cd4 pid xs) (entry : Entry s f a)
    (data : Resident t.external 0x100040350 bs) (size : bs.length ≤ 4096)
    (code : (gpr t 0).toNat = bs.length) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ AtLoop a s u 0x1cb9 pid (xs ++ bs.take (ResultIO.captureLimit-xs.length)) := by
  have bound := h.bound
  have lim : (gpr t 3).toNat ≤ ResultIO.captureLimit := by rw [h.count]; exact bound
  obtain ⟨b,pb,b4,b5,b14,b12,b3,b15,take,_⟩ := clampOutput h.site lim
  have hb := h.go entry pb b4 b5 b14 b12 b15 b3
  obtain ⟨c,pc,c4,c5,c14,c12,c15,dst,src,n,c3,c13⟩ := copyOutput pb.toSite
  have hc := hb.go entry pc c4 c5 c14 c12 c15 c3
  let more := bs.take (ResultIO.captureLimit-xs.length)
  have fit : xs.length + more.length ≤ ResultIO.captureLimit := by
    dsimp only [more]
    rw [List.length_take]
    omega
  have count : (gpr c 13).toNat = more.length := by
    rw [c13,take,code,h.count]
    dsimp only [more]
    rw [List.length_take]
    exact Nat.min_comm _ _
  obtain ⟨d,pd,hd,d13,output⟩ := hc.copy (bs := more) entry
    (by rw [dst,c3,BitVec.shiftLeft_zero]; exact BitVec.add_zero _) (src.trans hb.io)
    (by rw [n,← c13,count]) (by dsimp only [more]; rw [List.length_take]; omega)
    fit (by rw [pc.mem,pb.mem]; exact data.take _)
  obtain ⟨v,pv,v4,v5,v14,v12,v15,v3⟩ := advanceOutput hd.site
  have small : xs.length + more.length ≤ 16256 := fit
  have num : (gpr v 3).toNat = (xs ++ more).length := by
    rw [v3,d13,BitVec.toNat_add_of_lt (by rw [hd.count,count]; omega),hd.count,count,
      List.length_append]
  have hv := hd.move entry pv.ready pv.rip (by rw [pv.mem]; exact .refl)
    v4 v5 v14 v12 v15 num (by rw [List.length_append]; exact fit)
    (by rw [pv.mem]; exact output)
  obtain ⟨u,pu,u4,u5,u14,u12,u15,u3⟩ := continueDrain pv.toSite
  exact ⟨u,((pumpRoute (pb.join pc).route).join pd).join (pumpRoute (pv.join pu).route),
    hv.go entry pu u4 u5 u14 u12 u15 u3⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
