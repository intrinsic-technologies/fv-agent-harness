import Harness.Proofs.ProcessWorkRunDiagLineOps
import Harness.Proofs.ProcessWorkRunDiagText
import Harness.Proofs.ProcessResultsOverflowCharOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared ToolsEffects
open ToolsElf (charPutCode charPutFound)
open JobChannel.Controller (word)
open ProcessResults (Route)
open ProcessResults.Overflow (branchChar store1250 endChar)

variable {s t : CPU} {sp : Word} {n : Nat}

private theorem lineStore (site : Binary.Site charPutCode s 0x1247)
    (buf : Buffer sp s n) (small : n ≤ 36) (rsp : (stackPtr s).toNat + 8 = sp.toNat)
    (ptr : gpr s 7 = descriptor sp) (old : gpr s 0 = word n) (one : gpr s 1 = 1) :
    ∃ t, Route s t ∧ Binary.Site charPutCode t 0x125d ∧ Buffer sp t n ∧
      stackPtr t = stackPtr s ∧ stackTop t = stackTop s ∧ gpr t 5 = gpr s 5 ∧
      gpr t 7 = descriptor sp ∧ gpr t 1 = 1 := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  obtain ⟨start,area⟩ := buf.stack.atData (n := n) (k := 1) (by omega)
  have stk : (pushAddr s).toNat + 8 = (stackPtr s).toNat := by
    rw [pushAddr,sub_nat (by change 8 ≤ _; omega)]
    change (stackPtr s).toNat - 8 + 8 = _
    omega
  obtain ⟨a,push⟩ := ToolsTrace.pushReg site (buf.image.write (.inr (by omega)))
    0x1248 5 1 (push_r64_effect_step_data 0x100001247 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001247 0x55 (by decide)) rfl rfl rfl
  have spill : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [push.mem]
    exact change _ _ _ (by omega)
  have ha : Buffer sp a n := buf.keep spill (by unfold SpanAt; intros; omega)
  obtain ⟨u,pu,dst,zero,keep⟩ := lineAddress
    ⟨push.ready,push.rip,wide,ha.image.code charPutFound⟩ ha
    ((push.keep 7 (by decide)).trans ptr) ((push.keep 0 (by decide)).trans old)
  have hu : Buffer sp u n := ha.same pu.mem
  have addr : gpr u 0 + (gpr u 2 <<< 0) + 0 = storage sp + word n := by
    rw [dst,zero]
    simp
  obtain ⟨v,store⟩ := store1250 pu.toSite (hu.image.write (by rw [addr]; exact area))
  have delta : Changed u.external v.external (SpanAt (storage sp + word n) 1) := by
    rw [store.mem,addr]
    exact change _ _ _ (by omega)
  have hv : Buffer sp v n := hu.keep delta (by unfold SpanAt; intros; omega)
  obtain ⟨w,pw,kw⟩ := endChar ⟨store.ready,store.rip,wide,hv.image.code charPutFound⟩
    (by rw [store.regs,keep 1 (by decide),push.keep 1 (by decide),one])
    (by rw [store.regs,zero])
  have slot : stackPtr w = pushAddr s :=
    (kw 4 (by decide)).trans ((congrFun store.regs 4).trans ((keep 4 (by decide)).trans push.sp))
  have saved : stackTop w = gpr s 5 := by
    change memLoad w.external (stackPtr w) 64 = _
    rw [slot,pw.mem,delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),pu.mem,push.slot]
  have hw : Buffer sp w n := hv.same pw.mem
  obtain ⟨t,ready,ip,pop⟩ := ToolsTrace.popReg pw.toSite
    (hw.image.read (.inr (by rw [slot]; omega))) 0x125d 5 1
    (pop_r64_effect_step_data 0x10000125c 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000125c 0x5d (by decide)) rfl rfl rfl
  have ht : Buffer sp t n := hw.same pop.mem
  have st : stackPtr t = stackPtr s := by rw [pop.rsp,slot,pushAddr]; exact BitVec.sub_add_cancel _ _
  have route := (((Route.one push.trace).append (store.path pu)).append pw.route).join
    (.one pop.trace)
  refine ⟨t,route,⟨ready,ip,wide,ht.image.code charPutFound⟩,ht,st,?_,pop.set.trans saved,?_,?_⟩
  · change memLoad t.external (stackPtr t) 64 = memLoad s.external (stackPtr s) 64
    rw [st,pop.mem,pw.mem,delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),pu.mem,
      spill.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
  · rw [pop.keep 7 (by decide),kw 7 (by decide),store.regs,keep 7 (by decide),
      push.keep 7 (by decide),ptr]
  · rw [pop.keep 1 (by decide),kw 1 (by decide),store.regs,keep 1 (by decide),
      push.keep 1 (by decide),one]

theorem newline (site : Binary.Site body209a s 0x2192) (buf : Buffer sp s n)
    (small : n ≤ 36) (rsp : stackPtr s = sp) (bp : gpr s 5 = sp + 0xc0)
    (temp : gpr s 14 = descriptor sp) :
    ∃ t, Route s t ∧ Binary.Site body209a t 0x219f ∧ Buffer sp t (n+1) ∧
      stackPtr t = sp ∧ gpr t 5 = sp + 0xc0 := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  have cnt := buf.stack.locations.2.1
  obtain ⟨a,pa,arg,_,stack,base⟩ := lineArgs site
  have ha : Buffer sp a n := buf.same pa.mem
  have spA : stackPtr a = sp := stack.trans rsp
  have loc := buf.stack.pushLoc spA
  obtain ⟨b,call⟩ := call219a pa.toSite (ha.pushRoom spA)
  have hb : Buffer sp b n := ha.pushed spA call
  have ptr := (call.keep 7 (by decide)).trans (arg.trans temp)
  obtain ⟨c,pc,old,one,kc⟩ := lineLimit
    ⟨call.ready,call.rip,wide,hb.image.code charPutFound⟩ hb ptr small
  obtain ⟨d,pd,gd⟩ := branchChar pc.toSite
  rw [one,ite_eq_right (by decide)] at pd
  have hd : Buffer sp d n := hb.same (pd.mem.trans pc.mem)
  have spD : stackPtr d = pushAddr a := (congrFun gd 4).trans ((kc 4 (by decide)).trans call.sp)
  obtain ⟨e,pe,se,he,spE,saved,bpE,ptrE,oneE⟩ := lineStore pd.toSite hd small
    (by rw [spD]; exact loc) (by rw [gd,kc 7 (by decide),ptr]) (by rw [gd,old]) (by rw [gd,one])
  obtain ⟨f,put⟩ := incrementLine he.stack se he.image ptrE
  have val : memLoad e.external (descriptor sp + 8) 64 + gpr e 1 = word (n+1) := by
    rw [he.count,oneE,JobChannel.Controller.successor]
  have update := put.mem
  rw [val] at update
  obtain ⟨hf,delta⟩ := he.update (t := f) (by omega : n+1 ≤ 63) update
  have finish : Binary.Site charPutCode f 0x1261 := ⟨put.ready,put.rip,wide,hf.image.code charPutFound⟩
  have spF : stackPtr f = pushAddr a := (congrFun put.regs 4).trans (spE.trans spD)
  have top : stackTop f = pcAt 0x219f := by
    change memLoad f.external (stackPtr f) 64 = _
    change memLoad e.external (stackPtr e) 64 = memLoad d.external (stackPtr d) 64 at saved
    rw [spE,spD] at saved
    rw [spF,delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),saved,pd.mem,pc.mem,call.slot]
  obtain ⟨t,out⟩ := ToolsTrace.ret finish (hf.image.read (.inr (by rw [spF]; omega)))
    (by rw [top]; exact Nat.lt_of_lt_of_le (by decide) wide) rfl rfl
  have rip := out.rip.trans top
  have ht : Buffer sp t (n+1) := hf.same out.mem
  have toStore := (((Route.ofLocal pa.route).join (.one call.trace)).append pc.route).append pd.route
  have route := (toStore.join pe).join (.cons put.trace (.one (out.trace (by rw [rip]; exact call.resume))))
  refine ⟨t,route,⟨out.ready,rip,wide,ht.image.code body209aFound⟩,ht,?_,?_⟩
  · rw [out.rsp,spF,pushAddr,BitVec.sub_add_cancel,spA]
  · rw [out.keep 5 (by decide),put.regs,bpE,gd,kc 5 (by decide),call.keep 5 (by decide),base,bp]

end Harness.Proofs.ProcessWorkRun.Diagnostic
