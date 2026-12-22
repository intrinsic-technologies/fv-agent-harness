import Harness.Proofs.HighPC3040Forms

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
open JobChannel.Startup
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {i n len : Nat} {am : AddrMode} {bytes : List UInt8}

theorem readData {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (enc : LoadForm bytes am len n dst update)
    (data : siteAccess i = .data (n / 8) am) (size : bytes.length = len)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports loadForm i bytes := by
  refine preserves ?_ ok
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := mappedBytes (bytes := bytes) ip access data size
  exact ⟨am,len,n,dst,update,enc,⟨rfl,op.perms.1⟩,rfl⟩

theorem writeData {src : Operand n ⊕ BitVec n}
    (enc : StoreEncoding am len bytes n src)
    (data : siteAccess i = .data (n / 8) am) (size : bytes.length = len)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports storeForm i bytes := by
  refine preserves ?_ ok
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := mappedBytes (bytes := bytes) ip access data size
  exact ⟨am,len,n,src,enc,⟨rfl,op.perms.2⟩,rfl⟩

theorem byteLoad (reg : BitVec 3) (a : AddrMode) (hv : a.Valid)
    (hx : a.rexX = 0) (hb : a.rexB = 0)
    (data : siteAccess i = .data 1 a) (raw : bytes = 0x0f :: 0xb6 :: a.modrm reg :: a.tail)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports extendForm i bytes := by
  refine preserves ?_ ok
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s (a.addr s (offsetBy s.RIP bytes.length)) 1 :=
    mappedBytes (bytes := bytes) ip access data rfl
  have enc : ExtendEncoding reg a 1 bytes := by
    rw [raw]
    exact .plain 0xb6 1 (by decide) hx hb
  exact ⟨fun _ h => h,reg,a,1,hv,enc,op.span⟩

theorem loadWord (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (reg : BitVec 3) (a : AddrMode)
    (hv : a.Valid) (hx : rexX rex.toBitVec = a.rexX) (hb : rexB rex.toBitVec = a.rexB)
    (raw : bytes = rex :: 0x8b :: a.modrm reg :: a.tail)
    (data : siteAccess i = .data 8 a) (size : bytes.length = movLoadLen a)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports movLoadForm i bytes := by
  refine preserves ?_ ok
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := mappedBytes (bytes := bytes) ip access data size
  exact ⟨rex,reg,a,hr,hv,hx,hb,raw,⟨rfl,op.perms.1⟩,fun _ h => h⟩

theorem storeWord (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (reg : BitVec 3) (a : AddrMode)
    (hv : a.Valid) (hx : rexX rex.toBitVec = a.rexX) (hb : rexB rex.toBitVec = a.rexB)
    (raw : bytes = rex :: 0x89 :: a.modrm reg :: a.tail)
    (data : siteAccess i = .data 8 a) (size : bytes.length = 3 + a.tail.length)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports movStoreForm i bytes := by
  refine preserves ?_ ok
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := mappedBytes (bytes := bytes) ip access data size
  exact ⟨rex,reg,a,hr,hv,hx,hb,raw,⟨rfl,op.perms.2⟩,fun _ h => h⟩

theorem compareMemory
    (enc : ∀ s : Slot.CPU, ∃ eff, ReadAlu.Encoding s am len n bytes eff ∧
      _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff 0 = true ∧
      _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff 6 = true)
    (data : siteAccess i = .data n am) (size : bytes.length = len)
    (ok : Enough 65 (liveOut i)) : High.Supports ReadAlu.Form i bytes := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  obtain ⟨eff,instr,c,z⟩ := enc s
  have op := mappedBytes (bytes := bytes) ip access data size
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff,
    ⟨am,len,n,eff,instr,⟨rfl,op.perms.1⟩,fun _ h => h⟩, compared ok c z⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
