import Harness.Proofs.ProcessTransportConnectConfig
import Harness.Proofs.ProcessTransportCursorMemcpy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open Secure.Setup
variable {s : Slot.CPU}

open ToolsArgs (libSpill)
variable {bs : Bytes}

theorem macSteps (p : Setup.State s 0x1546) (ptr : gpr s 15 = stackPtr s)
    (fields : Fields s (stackPtr s)) (mac : ByteSource s accessAddr bs) (len : bs.length = 6) :
    ∃ t, Setup.State t 0x1556 ∧ SetupLink s t ∧ Saved s t ∧ gpr t 15 = stackPtr t ∧
      Fields t (stackPtr t) ∧ Resident t.external (stackPtr t) bs := by
  obtain ⟨a,pa,ga,la⟩ := configEdit (op := op1546 p.wide) p.here.start 0x154b 2 6
    (pinned1546 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb,lb⟩ := configEdit (op := op154b p.wide) pa 0x154e 7 (gpr a 15)
    (pinned154b p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,lc⟩ := configEdit (op := op154e p.wide) pb 0x1551 6 (gpr b 14)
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
  obtain ⟨layout,data⟩ := copyLayout pu (Nat.lt_of_lt_of_le (by decide) p.wide)
    room (x.trans up.symm) y (pre.start.mac mac len) len
  obtain ⟨t,r,cert⟩ := certMemcpyRet (pu.toFrame.site Ulib.memcpyFound) layout data z
    (by rw [len]; decide) (by rw [pu.bank.top]; decide)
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
  have invoke := SetupLink.one (ServiceStep.ofStep q.here (op1551 p.wide)
    ⟨q.rip,q.bank.room⟩ (pinned1551 p.wide) call.step (pos := by change 0 < 5; decide)
    (flow := by rw [call.rip]; decide)) call.rip pushed pu.top
  have all : Binary.Change u t globalEnd ((stackPtr s).toNat+6) :=
    (change.expand high (by omega)).then (ch.expand p.top (Nat.le_refl _))
  have done := SetupLink.copy cert all (r.rip.trans pu.bank.top)
  have mapped : Fields u (stackPtr s) := by
    exact fields.move ((Binary.Change.still pc.mem).then pushed) (by change (stackPtr u).toNat+8 ≤ _; omega) p.fit
  refine ⟨t,p.carry saved r.ready (r.rip.trans pu.bank.top)
    ((k 3 (by decide)).trans q.bx) (by rw [k 14 (by decide),gc,gb,ga]; rfl)
    (by rw [k 5 (by decide),gc,gb,ga]; rfl),(((la.join lb).join lc).join invoke).join done,
    saved,by rw [st,k 15 (by decide),gc,gb,ga]; exact ptr,?_,by rw [st,← x]; exact bytes⟩
  rw [st]
  exact (mapped.move change (by omega) p.fit).move ch (Nat.le_refl _) p.fit

end JobChannel.HTTPS.Agent.ServiceElf.Transport
