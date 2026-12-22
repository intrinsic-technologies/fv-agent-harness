import Harness.Proofs.ServiceObservableCalendarRegisters
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (StoreEncoding)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

private theorem store {am : AddrMode} {len : Nat} {value : Operand 32 ⊕ BitVec 32}
    (sim : StoreTransport) (p : Horizon r k t)
    (pin : Slice image i raw) (code : StoreEncoding am len raw 32 value)
    (op : siteAccess i = .data 4 am := by rfl)
    (size : raw.length = len := by rfl)
    (mask : liveOut i = needed (pcAt i) := by decide)
    (width : siteLength i = raw.length := by rfl) : ExecutesSite r t i := by
  refine execute (form := @storeForm) sim p pin ?_ width
  intro s _ ip data
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [op,size] at data
  have offered : OperandBytes s (am.addr s (pcAt i + BitVec.ofNat 64 len)) 4 := data
  refine ⟨am,len,32,value,code,⟨rfl,?_⟩,by rw [mask] <;> rfl⟩
  rw [ip]
  exact offered.perms.2

private theorem timeLoad (sim : MovLoadTransport) (p : Horizon r k t) :
    ExecutesSite r t 0x1014 := by
  refine execute (form := @movLoadForm) sim p (raw := [0x48,0x8B,0x0F])
    (Ops.pinned1014 (σ := Slot.Mem) (by decide)) ?_
  intro s _ _ data
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have offered : OperandBytes s (gpr s 7 + 0) 8 := data
  exact ⟨0x48,1,.base 7 .none,by decide,by decide,by decide,by decide,rfl,
    ⟨rfl,offered.perms.1⟩,noFlags (by decide)⟩

private theorem monthLoad (sim : ExtendTransport) (p : Horizon r k t) :
    ExecutesSite r t 0x1168 := by
  refine execute (form := @extendForm) sim p (raw := [0x46,0x0F,0xB6,0x5C,0x0F,0x01])
    (Ops.pinned1168 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip data
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  let am : AddrMode := .sib 7 (some 9) 0 (.d8 1)
  have offered : OperandBytes s (am.addr s (pcAt 0x1168 + 6)) 1 := data
  have valid : am.Valid := by
    unfold am
    exact ⟨by decide, fun _ => by decide⟩
  refine ⟨noFlags (by decide),3,am,1,valid,?_,?_⟩
  · have bytes : 0x46 :: 0x0F :: 0xB6 :: am.modrm 3 :: am.tail =
        [0x46,0x0F,0xB6,0x5C,0x0F,0x01] := by
      unfold am
      decide +kernel
    rw [← bytes]
    exact ExtendEncoding.rex (reg := 3) (am := am) 0xb6 1 (by decide) 0x46 (by decide) rfl rfl
  · rw [ip]
    exact offered.span

theorem memory (load : MovLoadTransport) (extend : ExtendTransport)
    (write : StoreTransport) (p : Horizon r k t) : Memory r t :=
  ⟨timeLoad load p,
    store write p (i := 0x1074) (raw := [0x89, 0x56, 0x18]) (am := (.base 6 (.d8 0x18))) (len := 3)
      (Ops.pinned1074 (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 2 (.base 6 (.d8 0x18)) (by decide) (by decide) (by decide)),
    store write p (i := 0x112c) (raw := [0x89, 0x46, 0x1C]) (am := (.base 6 (.d8 0x1c))) (len := 3)
      (Ops.pinned112c (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 0 (.base 6 (.d8 0x1c)) (by decide) (by decide) (by decide)),
    monthLoad extend p,
    store write p (i := 0x1196) (raw := [0x89, 0x56, 0x14]) (am := (.base 6 (.d8 0x14))) (len := 3)
      (Ops.pinned1196 (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 2 (.base 6 (.d8 0x14)) (by decide) (by decide) (by decide)),
    store write p (i := 0x1199) (raw := [0x89, 0x7E, 0x10]) (am := (.base 6 (.d8 0x10))) (len := 3)
      (Ops.pinned1199 (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 7 (.base 6 (.d8 0x10)) (by decide) (by decide) (by decide)),
    store write p (i := 0x11b6) (raw := [0x44, 0x89, 0x46, 0x0C]) (am := (.base 6 (.d8 0xc))) (len := 4)
      (Ops.pinned11b6 (σ := Slot.Mem) (by decide))
      (.mov_m32_r32 0x44 (by decide) 0 (.base 6 (.d8 0xc)) (by decide) (by decide) (by decide)),
    store write p (i := 0x11d6) (raw := [0x89, 0x7E, 0x08]) (am := (.base 6 (.d8 0x8))) (len := 3)
      (Ops.pinned11d6 (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 7 (.base 6 (.d8 0x8)) (by decide) (by decide) (by decide)),
    store write p (i := 0x120b) (raw := [0x89, 0x7E, 0x04]) (am := (.base 6 (.d8 0x4))) (len := 3)
      (Ops.pinned120b (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 7 (.base 6 (.d8 0x4)) (by decide) (by decide) (by decide)),
    store write p (i := 0x1210) (raw := [0x89, 0x0E]) (am := (.base 6 .none)) (len := 2)
      (Ops.pinned1210 (σ := Slot.Mem) (by decide))
      (.mov_m32_r32_low 1 (.base 6 .none) (by decide) (by decide) (by decide)),
    store write p (i := 0x1212) (raw := [0xC7, 0x46, 0x20, 0x00, 0x00, 0x00, 0x00]) (am := (.base 6 (.d8 0x20))) (len := 7)
      (Ops.pinned1212 (σ := Slot.Mem) (by decide))
      (.mov_m32_imm32 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0)⟩

private theorem stackOp (sim : StackTransport) (p : Horizon r k t)
    (pin : Slice image i raw)
    (enc : ∀ s : Slot.CPU, (siteAccess i).Mapped s i raw.length → StackForm s raw)
    (len : siteLength i = raw.length := by rfl)
    (mask : liveOut i = needed (pcAt i) := by decide) : ExecutesSite r t i :=
  execute (form := @stackForm) sim p pin
    (fun s _ _ data => ⟨enc s data,by rw [mask] <;> rfl⟩) len

private theorem finish (sim : RetTransport) (p : Horizon r k t) : ExecutesSite r t 0x121e := by
  refine execute (form := @retForm) sim p (raw := [0xc3])
    (Ops.pinned121e (σ := Slot.Mem) (by decide)) ?_
  intro s _ _ data
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have offered : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := data
  exact ⟨rfl,⟨⟨rfl,offered.1.perms.1⟩,offered.2⟩,rfl⟩

theorem stack (sim : StackTransport) (ret : RetTransport)
    (p : Horizon r k t) : Stack r t :=
  ⟨stackOp sim p (i := 0x1127) (raw := [0x55])
      (Ops.pinned1127 (σ := Slot.Mem) (by decide))
      (fun s data => .push 0x55 (by decide)
        (show OperandBytes s (pushAddr s) 8 from data).perms.2),
    stackOp sim p (i := 0x112b) (raw := [0x53])
      (Ops.pinned112b (σ := Slot.Mem) (by decide))
      (fun s data => .push 0x53 (by decide)
        (show OperandBytes s (pushAddr s) 8 from data).perms.2),
    stackOp sim p (i := 0x121c) (raw := [0x5B])
      (Ops.pinned121c (σ := Slot.Mem) (by decide))
      (fun s data => .pop 0x5b (by decide)
        (show OperandBytes s (stackPtr s) 8 from data).perms.1),
    stackOp sim p (i := 0x121d) (raw := [0x5D])
      (Ops.pinned121d (σ := Slot.Mem) (by decide))
      (fun s data => .pop 0x5d (by decide)
        (show OperandBytes s (stackPtr s) 8 from data).perms.1),
    finish ret p⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
