import Harness.Proofs.ProcessTransportAppHandshakeGuards
import Harness.Proofs.HighStrcmpSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s : Slot.CPU} {i n : Nat} {vs : List Word}

open Secure.Setup
open ToolsArgs (libSpill CStringAt LibLayout Returned)
variable {bs : Bytes}

def NameBody (s : Slot.CPU) (body : Slot.CPU → Slot.CPU → Prop) : Prop :=
  ∀ {u : Slot.CPU} {xs ys : Bytes},
    stackPtr u = pushAddr s → stackTop u = pcAt 0x15f0 →
    SafeReturn (stackTop u) → Binary.Site Ulib.strcmpCode u 0xe0 → LibLayout Ulib.strcmpCode u →
    (∀ v : Slot.CPU, v.external = libSpill u →
      CStringAt v (gpr u 7) xs ∧ CStringAt v (gpr u 6) ys) →
    ∃ t r, Returned Ulib.strcmpCode u t (libSpill u) ((r : BitVec 32).setWidth 64) ∧
      body u t ∧ (r = 0 ↔ xs = ys)

theorem compareNameWith {body : Slot.CPU → Slot.CPU → Prop} (strcmp : NameBody s body)
    (p : Setup.State s 0x15e1) (src : CStringAt s (gpr s 0) bs)
    (low : (gpr s 0).toNat + (bs ++ [0]).length ≤ globalEnd) :
    ∃ b u t, AppSend.Path s b 0x15eb ∧ Setup.State b 0x15eb ∧ stackPtr b = stackPtr s ∧
      Pushed b u 0xe0 (pcAt 0x15f0) ∧ ServiceStep b u ∧ body u t ∧
      Setup.State t 0x15f0 ∧ SameTransport s t ∧ Saved s t ∧
      (dword t 0 = 0 ↔ bs = "http/1.1".toUTF8.data.toList) := by
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start p.here).edit (op := op15e1 p.wide) 0x15e8 6 alpnAddr
    (pinned15e1 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op15e8 p.wide) 0x15eb 7 (gpr a 0)
    (pinned15e8 p.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  have q := p.advance (asCpu pb) sp (by rw [gb,ga]; exact p.bx) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨u,c⟩ := q.here.call q.bank.room 0xe0 0x15f0 0xffffeaf0
    (pinned15eb p.wide) rfl rfl (by decide)
  obtain ⟨pu,du,fu,dist⟩ := q.toPoint.push c
  have ch := Binary.store c.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at ch
  have room := pu.high
  have high : globalEnd ≤ (stackPtr u).toNat-8 := by omega
  have small : (stackPtr u).toNat-8 ≤ 2^64 := by have := (stackPtr u).isLt; omega
  have args : ∀ v : Slot.CPU, v.external = libSpill u →
      CStringAt v (gpr u 7) bs ∧ CStringAt v (gpr u 6) "http/1.1".toUTF8.data.toList := by
    intro v mem
    have change := ((Binary.Change.still (s := s) pb.mem).then
      (ch.expand (by omega) (Nat.le_refl _))).then ((spill pu mem).expand (Nat.le_refl _) (by omega))
    have left : gpr u 7 = gpr s 0 := by rw [c.keep 7 (by decide),gb,ga]; rfl
    have right : gpr u 6 = alpnAddr := by rw [c.keep 6 (by decide),gb,ga]; rfl
    rw [left,right]
    exact ⟨⟨src.src.move change (Nat.le_trans low high) small,src.clean⟩,
      (p.access.policy.source alpn_pin).move change (Nat.le_trans (by decide) high) small,by decide⟩
  have safe : SafeReturn (stackTop u) := by rw [pu.bank.top]; decide
  have step := ServiceStep.ofStep q.here (op15eb p.wide) ⟨q.rip,q.bank.room⟩
    (pinned15eb p.wide) c.step (flow := by rw [c.rip]; decide)
  have addr : stackPtr u = pushAddr s := by
    simp only [c.sp,pushAddr,show stackPtr b = stackPtr s from sp]
  obtain ⟨t,r,h,cert,eq⟩ := strcmp addr pu.bank.top safe (pu.toFrame.site Ulib.strcmpFound)
    (lib pu (Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.strcmpFound) args
  have saved := spill pu h.mem
  have d := du.join (Delta.stack saved high (by omega))
  have st : stackPtr t = stackPtr b := by rw [h.sp,c.sp,pushAddr,BitVec.sub_add_cancel]
  have delta := (Saved.same pb.mem sp).join (Saved.stable d st (fu.then (flags_stack saved high)))
  have k := thenKept (singleKept c.keep) h.saved
  have same : SameTransport s t :=
    SameTransport.trans (t := b) (by intro x _; rw [pb.mem])
      ((SameTransport.above ch (Nat.le_trans (by decide) pu.top)).trans
        (SameTransport.above saved (Nat.le_trans (by decide) high)))
  refine ⟨b,u,t,pb,q,sp,c,step,cert,p.carry delta h.ready (h.rip.trans pu.bank.top)
    ((k 3 (by decide)).trans q.bx) (by rw [k 14 (by decide),gb,ga]; rfl)
    (by rw [k 5 (by decide),gb,ga]; rfl),same,delta,?_⟩
  rw [dword,h.value,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]; exact eq

theorem compareName (strcmp : HighStrcmp) (p : Setup.State s 0x15e1) (src : CStringAt s (gpr s 0) bs)
    (low : (gpr s 0).toNat + (bs ++ [0]).length ≤ globalEnd) :
    ∃ t, Setup.State t 0x15f0 ∧ (∃ u, AppSend.CleanWalk s u ∧ CertWalk u t) ∧
      SameTransport s t ∧ Saved s t ∧ (dword t 0 = 0 ↔ bs = "http/1.1".toUTF8.data.toList) := by
  have body : NameBody s CertWalk := by
    intro u xs ys _ _ safe site layout args
    exact strcmp safe site layout args
  obtain ⟨b,u,t,path,_,_,push,edge,walk,q,same,d,eq⟩ := compareNameWith body p src low
  have step := AppSend.CleanWalk.one edge (by rw [push.rip]; decide)
  exact ⟨t,q,⟨u,path.clean.join step,walk⟩,same,d,eq⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
