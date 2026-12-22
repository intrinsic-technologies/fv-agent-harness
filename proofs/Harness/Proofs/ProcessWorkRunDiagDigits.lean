import Harness.Proofs.ProcessWorkRunDiagCapacity
import Harness.Proofs.ProcessResultsDecimalMinusStep
import Harness.Proofs.ProcessResultsDecimalMinusCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared ToolsEffects
open JobChannel.Controller (word)
open ProcessResults (Route)
open ProcessResults.Decimal (minusCode minusFound minusCopy minusCertified Inputs
  digits digitsBound minusIteration)
open ServiceElf.Http (decimal)
open ServiceElf.Buffer.Decimal (num amount)
variable {s t : CPU} {sp : Word} {bs : JobChannel.Bytes}

private theorem copyDigits (site : Binary.Site minusCode s 0x148a)
    (buf : Buffer sp s 16) (frame : NumberFrame sp s)
    (arg : gpr s 7 = descriptor sp) (off : gpr s 8 = 16)
    (count : gpr s 10 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20)
    (source : JobChannel.CoreTransfer.Resident s.external (gpr s 9) bs)
    (span : (gpr s 9).toNat + bs.length + 27 = sp.toNat) :
    ∃ t, Route s t ∧ ReadyToStep t ∧ t.RIP = pcAt 0x14e5 ∧
      Buffer sp t (16 + bs.length) ∧ NumberFrame sp t := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  have cnt := buf.stack.locations.2.1
  obtain ⟨dst,area⟩ := buf.stack.atData (n := 16) (k := bs.length) (by omega)
  obtain ⟨a,pa,src,out,index,len,ptr,rsp,temp⟩ := digitSetup site buf arg off count pos size
  have ha : Buffer sp a 16 := buf.same pa.mem
  have fa : NumberFrame sp a := frame.keep buf.stack (by rw [pa.mem]; exact Changed.refl) rsp temp
  have inputs : Inputs minusCopy a (gpr s 9) (storage sp + word 16) bs :=
    ⟨ha.image,by rw [pa.mem]; exact source,.inr (by omega),area,by omega,.inr (by omega),
      src,out,len⟩
  obtain ⟨b,copy⟩ := Inputs.copy minusCertified inputs pa.toSite index pos
  have hb : Buffer sp b 16 := ha.keep copy.change (by unfold SpanAt; intros; omega)
  have fb : NumberFrame sp b := fa.keep buf.stack
    (copy.change.widen (by unfold SpanAt scratch; intros; omega))
    (copy.keep 4 (by decide) (by decide)) (copy.keep 14 (by decide) (by decide))
  obtain ⟨t,put⟩ := incrementDigits buf.stack copy.finish hb.image
    ((copy.keep 7 (by decide) (by decide)).trans ptr)
  have value : memLoad b.external (descriptor sp + 8) 64 + gpr b 10 =
      word (16 + bs.length) := by
    rw [hb.count,copy.keep 10 (by decide) (by decide),len]
    unfold word
    rw [BitVec.ofNat_add]
  have update := put.mem
  rw [value] at update
  obtain ⟨ht,change⟩ := hb.update (t := t) (by omega : 16 + bs.length ≤ 63) update
  have ft : NumberFrame sp t := fb.keep buf.stack
    (change.widen (by unfold SpanAt scratch; intros; omega))
    (congrFun put.regs 4) (congrFun put.regs 14)
  exact ⟨t,(Route.ofLocal (pa.route.join copy.path)).join (.one put.trace),
    put.ready,put.rip,ht,ft⟩

private theorem numberBody (ready : ReadyToStep s) (ip : s.RIP = pcAt 0x1460)
    (buf : Buffer sp s 16) (frame : NumberFrame sp s) (arg : gpr s 7 = descriptor sp)
    (off : gpr s 8 = 16) (stride : gpr s 1 = 0x100000000)
    (count : gpr s 10 = 0) (factor : gpr s 11 = 0xcccccccccccccccd)
    (top : (gpr s 9).toNat + 27 = sp.toNat) :
    ∃ t n, Route s t ∧ ReadyToStep t ∧ t.RIP = pcAt 0x14e5 ∧
      Buffer sp t n ∧ NumberFrame sp t ∧ n ≤ 36 := by
  have start : Binary.Site minusCode s 0x1460 := ⟨ready,ip,wide,buf.image.code minusFound⟩
  let n := (gpr s 6).toNat
  have small : n < 2^64 := (gpr s 6).isLt
  have input : gpr s 6 = num n := by
    change gpr s 6 = BitVec.ofNat 64 (gpr s 6).toNat
    simp
  obtain ⟨pos,size⟩ := digitsBound n small
  have lo := buf.stack.low
  have hi := buf.stack.high
  obtain ⟨a,res⟩ := digits minusIteration (by decide) (by decide)
    (i := 0) start buf.image small input factor stride count
    (by change 0x103ef0000 + (decimal n).length ≤ (gpr s 9).toNat; omega)
    (by change (gpr s 9).toNat ≤ _; omega)
  have span : (gpr a 9).toNat + (decimal n).length = (gpr s 9).toNat := res.ptr
  have delta : Changed s.external a.external (SpanAt (gpr a 9) (decimal n).length) := res.frame
  have ha : Buffer sp a 16 := buf.keep delta (by unfold SpanAt; intros; omega)
  have fa : NumberFrame sp a := frame.keep buf.stack
    (delta.widen (by unfold SpanAt scratch; intros; omega))
    (res.regs 4 (by decide)) (res.regs 14 (by decide))
  have len : gpr a 10 = amount (decimal n).length := by
    have eq := res.count
    rw [Nat.zero_add] at eq
    exact eq
  obtain ⟨t,path,rt,it,ht,ft⟩ := copyDigits (bs := decimal n) res.site ha fa
    ((res.regs 7 (by decide)).trans arg) ((res.regs 8 (by decide)).trans off)
    len pos size res.data (by omega)
  exact ⟨t,_,(Route.ofLocal res.route).join path,rt,it,ht,ft,by omega⟩

theorem number (site : Binary.Site body209a s 0x2187) (buf : Buffer sp s 15)
    (rsp : stackPtr s = sp) (bp : gpr s 5 = sp + 0xc0)
    (neg : (gpr s 3).toInt < 0) (temp : gpr s 14 = descriptor sp) :
    ∃ t n, Route s t ∧ Binary.Site body209a t 0x2192 ∧ Buffer sp t n ∧ n ≤ 36 ∧
      stackPtr t = sp ∧ gpr t 5 = sp + 0xc0 ∧ gpr t 14 = descriptor sp := by
  obtain ⟨a,pa,arg,value,desc,stack,base⟩ := numberArgs site
  obtain ⟨b,pb,rb,ib,hb,fb,ptr,off,stride,count,factor,top⟩ :=
    numberStart pa.toSite (buf.same pa.mem) (stack.trans rsp) (base.trans bp)
      (arg.trans temp) (desc.trans temp) (by rw [value]; exact neg)
  obtain ⟨c,n,pc,rc,ic,hc,fc,bound⟩ := numberBody rb ib hb fb ptr off stride count factor top
  obtain ⟨t,pt,st,ht,regs⟩ := numberFinish rc ic hc fc
  exact ⟨t,n,(((Route.ofLocal pa.route).join pb).join pc).join pt,st,ht,bound,regs⟩

end Harness.Proofs.ProcessWorkRun.Diagnostic
