import Harness.Proofs.HighAdmitCleanLib
import Harness.Proofs.ProcessTransportConnectTraceConfig

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open Secure.Setup
open ToolsArgs (libSpill)
variable {s : Slot.CPU} {bs : Bytes}

theorem traceMac (p : Setup.State s 0x1546) (ptr : gpr s 15 = stackPtr s)
    (fields : Fields s (stackPtr s)) (mac : ByteSource s accessAddr bs) (len : bs.length = 6) :
    ∃ t, Setup.State t 0x1556 ∧ ConfigPath s t ∧ Saved s t ∧ gpr t 15 = stackPtr t ∧
      Fields t (stackPtr t) ∧ Resident t.external (stackPtr t) bs := by
  obtain ⟨a,pa,ga,la⟩ := traceEdit (op := op1546 p.wide) p.here.start 0x154b 2 6
    (pinned1546 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb,lb⟩ := traceEdit (op := op154b p.wide) pa 0x154e 7 (gpr a 15)
    (pinned154b p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,lc⟩ := traceEdit (op := op154e p.wide) pb 0x1551 6 (gpr b 14)
    (pinned154e p.wide) pb.ip rfl rfl
  have sp : gpr c 4 = gpr s 4 := by rw [gc,gb,ga]; rfl
  have q := p.advance pc sp (by rw [gc,gb,ga]; exact p.bx)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨u,call⟩ := q.here.call q.bank.room 0x1f 0x1556 0xffffeac9
    (pinned1551 p.wide) rfl rfl (by decide)
  obtain ⟨pu,du,fu,dist⟩ := q.toPoint.push call
  have spc : stackPtr c = stackPtr s := sp
  have up : stackPtr u + 8 = stackPtr s := by rw [call.sp,pushAddr,BitVec.sub_add_cancel,spc]
  have x : gpr u 7 = stackPtr s := by rw [call.keep 7 (by decide),gc,gb,ga]; exact ptr
  have y : gpr u 6 = accessAddr := by rw [call.keep 6 (by decide),gc,gb,ga]; exact p.mac
  have z : gpr u 2 = BitVec.ofNat 64 bs.length := by rw [call.keep 2 (by decide),gc,gb,ga,len]; rfl
  rw [spc] at du dist
  have pre := (Delta.same pc.mem).join du
  have room : WritableRange u (gpr u 7) bs.length := by rw [x,len]; exact p.room.move pre.change
  obtain ⟨layout,data⟩ := Secure.Setup.copyLayout pu (Nat.lt_of_lt_of_le (by decide) p.wide)
    room (x.trans up.symm) y (pre.start.mac mac len) len
  obtain ⟨t,r,cert⟩ := protectedStackMemcpyRet (j := 0x1556) (pu.toFrame.site Ulib.memcpyFound) layout data z
    (by rw [len]; decide) (by rw [pu.bank.top]; decide)
    (by change globalEnd + 8 ≤ (stackPtr u).toNat; have := pu.high; omega)
    (by rw [x]; exact p.top)
    (by rw [x,len]; have := p.fit; omega) (by decide) pu.bank.top
  let v : Slot.CPU := {u with external := libSpill u}
  have eq : v.external = libSpill u := rfl
  have change := spill pu eq
  have ch := prefixChange room eq r.mem (Nat.le_refl _)
  have bytes : Resident t.external (gpr u 7) bs :=
    fun i lt => prefixData room eq change (Nat.le_refl _) r.mem i lt lt
  rw [x,len] at ch
  have st := r.sp.trans up
  have high : globalEnd ≤ (stackPtr u).toNat-8 := by have := pu.high; omega
  have mem := (pre.widen (larger := (stackPtr s).toNat+24) (by omega)).join
    ((Delta.stack change high (by omega)).join (Delta.stack ch p.top (by omega)))
  have flags := (((flags_same pc.mem).then fu).then (flags_stack change high)).then (flags_stack ch p.top)
  have saved : Saved s t := ⟨mem,st,flags⟩
  have k := thenKept (singleKept call.keep) r.saved
  have pushed := Binary.store call.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at pushed
  have invoke := ConfigPath.one q.rip (ServiceStep.ofStep q.here (op1551 p.wide)
    ⟨q.rip,q.bank.room⟩ (pinned1551 p.wide) call.step (pos := by change 0 < 5; decide)
    (flow := by rw [call.rip]; decide)) call.rip pushed pu.top
  have all : Binary.Change u t globalEnd ((stackPtr s).toNat+6) :=
    (change.expand high (by omega)).then (ch.expand p.top (Nat.le_refl _))
  have done := ConfigPath.copy (CleanProtectedWalk.ofReturn cert r) all (r.rip.trans pu.bank.top)
  have mapped : Fields u (stackPtr s) := by
    exact fields.move ((Binary.Change.still pc.mem).then pushed) (by change (stackPtr u).toNat+8 ≤ _; omega) p.fit
  refine ⟨t,p.carry saved r.ready (r.rip.trans pu.bank.top)
    ((k 3 (by decide)).trans q.bx) (by rw [k 14 (by decide),gc,gb,ga]; rfl)
    (by rw [k 5 (by decide),gc,gb,ga]; rfl),(((la.join lb).join lc).join invoke).join done,
    saved,by rw [st,k 15 (by decide),gc,gb,ga]; exact ptr,?_,by rw [st,← x]; exact bytes⟩
  rw [st]
  exact (mapped.move change (by omega) p.fit).move ch (Nat.le_refl _) p.fit

theorem prepareSetup {s : Slot.CPU} {mac : Bytes}
    (p : Setup.State s 0x1519) (access : GlobalAccess s)
    (src : Resident s.external accessAddr mac) (len : mac.length = 6) :
    ∃ c u, ConfigPath s c ∧ Setup.Saved s c ∧ Setup.State c 0x1559 ∧
      Pushed c u 0x27d (pcAt 0x155e) ∧ Retry.SetupEntry u mac := by
  obtain ⟨other,h,sz⟩ := p.access.mac
  have first : ByteSource s accessAddr mac := ⟨fun i hi => h.read i (by omega),src⟩
  obtain ⟨a,pa,wa,da,ptr,fields⟩ := traceDestination p
  have data := da.delta.start.mac first len
  obtain ⟨b,pb,wb,db,base,layout,bytes⟩ := traceMac pa ptr fields data len
  obtain ⟨c,pc,gc,lc⟩ := traceEdit (op := op1556 p.wide) pb.here.start 0x1559 7 (gpr b 15)
    (pinned1556 p.wide) pb.rip rfl rfl
  have sp : gpr c 4 = gpr b 4 := by rw [gc]; rfl
  have q := pb.advance pc sp (by rw [gc]; exact pb.bx)
    (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨u,call⟩ := q.here.call q.bank.room 0x27d 0x155e 0xffffed1f
    (pinned1559 p.wide) rfl rfl (by decide)
  have saved := (da.join db).join (.same pc.mem sp)
  obtain ⟨pt,d,_,dist⟩ := q.toPoint.push call
  have entry : Retry.NetworkEntry u 0x27d 1 (pcAt 0x155e) :=
    ⟨⟨pt.mapped,p.wide,pt.ready,pt.rip,pt.bank.free.fewer (by decide),pt.bank.used⟩,
      (access.keep saved.delta.change).keep d.change,by have := pt.high; omega⟩
  have ip : gpr u 7 = stackPtr b := by rw [call.keep 7 (by decide),gc]; exact base
  have orig := d.start.mac (saved.delta.start.mac first len) len
  refine ⟨c,u,(wa.join wb).join lc,saved,q,call,entry,?_,orig.data,?_,?_,?_,?_⟩
  · have change := Binary.store call.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
    rw [← call.sp] at change
    have block := (Binary.Change.still pc.mem).then change
    rw [show stackPtr c = stackPtr b from sp] at dist
    have dest := layout.move block (by omega) pb.fit
    unfold Destination
    rw [ip]
    refine ⟨⟨mac,orig,len,?_⟩,dest.first,dest.second,dest.last⟩
    intro i lt
    have addr := pb.room.address (i := i) (by omega)
    rw [block.other _ (.inr (by omega))]
    exact bytes i lt
  all_goals rw [ip,← show stackPtr c = stackPtr b from sp]
  · omega
  · exact d.change.read ⟨q.one.low,q.one.mem⟩
  · exact d.change.read ⟨q.two.low,q.two.mem⟩
  · exact d.change.read ⟨q.three.low,q.three.mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
