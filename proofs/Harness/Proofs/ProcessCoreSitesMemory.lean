import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites.Memory
open JobChannel.Startup JobChannel.Controller
open X86 X86.Machine X86.Helpers X86Proofs
open _root_.Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private def OperandAt (off : Nat) (am : AddrMode) (len n : Nat) : Prop :=
  ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
    Compiled.operandAt off s = some (am.addr s (offsetBy (pcAt off) len),n)

private theorem OperandAt.permissions {off len n : Nat} {am : AddrMode}
    {home : Window.Home} {live : Window.Present} {s : Virtual.Cpu home live}
    (addr : OperandAt off am len n) (ip : s.RIP = pcAt off) (access : Compiled.Access off s)
    (size : 0 < n ∧ n ≤ 64) :
    DataReadable s (am.addr s (offsetBy s.RIP len)) n ∧
      DataWritable s (am.addr s (offsetBy s.RIP len)) n := by
  rw [ip]
  exact access.perms (addr home live s) size.1 size.2

private theorem loadAt (tr : LoadTransport) (off : Nat) {bytes : List UInt8} {am : AddrMode}
    {len n : Nat} {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (enc : LoadForm bytes am len n dst update)
    (addr : OperandAt off am len (n / 8) := by intro _ _ _; kernel_rfl)
    (size : 0 < n / 8 ∧ n / 8 ≤ 64 := by decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes := by
  refine AtBytes.preserving (forms := loadForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  exact ⟨am,len,n,dst,update,enc,⟨rfl,(addr.permissions ip access size).1⟩,rfl⟩

private theorem storeAt (tr : StoreTransport) (off : Nat) {bytes : List UInt8} {am : AddrMode}
    {len n : Nat} {src : Operand n ⊕ BitVec n} (enc : StoreEncoding am len bytes n src)
    (addr : OperandAt off am len (n / 8) := by intro _ _ _; kernel_rfl)
    (size : 0 < n / 8 ∧ n / 8 ≤ 64 := by decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes := by
  refine AtBytes.preserving (forms := storeForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  exact ⟨am,len,n,src,enc,⟨rfl,(addr.permissions ip access size).2⟩,rfl⟩

private theorem load64At (tr : MovLoadTransport) (off : Nat) (rex : UInt8)
    (reg : BitVec 3) (am : AddrMode) (hr : RexWPrefix rex.toBitVec := by decide)
    (hv : am.Valid := by decide) (hx : rexX rex.toBitVec = am.rexX := by decide)
    (hb : rexB rex.toBitVec = am.rexB := by decide)
    (addr : OperandAt off am (movLoadLen am) 8 := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (rex :: 0x8B :: am.modrm reg :: am.tail) := by
  refine AtBytes.preserving (forms := movLoadForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  exact ⟨rex,reg,am,hr,hv,hx,hb,rfl,⟨rfl,(addr.permissions ip access (by decide)).1⟩,
    fun _ bit => bit⟩

private theorem store64At (tr : MovStoreTransport) (off : Nat) (rex : UInt8)
    (reg : BitVec 3) (am : AddrMode) (hr : RexWPrefix rex.toBitVec := by decide)
    (hv : am.Valid := by decide) (hx : rexX rex.toBitVec = am.rexX := by decide)
    (hb : rexB rex.toBitVec = am.rexB := by decide)
    (addr : OperandAt off am (3 + am.tail.length) 8 := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (rex :: 0x89 :: am.modrm reg :: am.tail) := by
  refine AtBytes.preserving (forms := movStoreForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  exact ⟨rex,reg,am,hr,hv,hx,hb,rfl,⟨rfl,(addr.permissions ip access (by decide)).2⟩,
    fun _ bit => bit⟩

private theorem extendAt (tr : ExtendTransport) (off : Nat) (reg : BitVec 3) (am : AddrMode)
    {bytes : List UInt8} (enc : ExtendEncoding reg am 1 bytes) (hv : am.Valid := by decide)
    (addr : OperandAt off am bytes.length 1 := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes := by
  refine AtBytes.preserving (forms := extendForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  exact ⟨fun _ bit => bit,reg,am,1,hv,enc,(addr.permissions ip access (by decide)).1.mem.1⟩

private theorem cmpAt (tr : ReadAlu.Transport) (off : Nat) (am : AddrMode) (n : Nat)
    {bytes : List UInt8}
    (op : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      ∃ eff, ReadAlu.Encoding s am (3 + am.tail.length) n bytes eff ∧
        ∀ (known : Nat → Bool) (i : Nat), i = 0 ∨ i = 6 ∨ i = 7 ∨ i = 11 →
          _root_.Harness.Proofs.ProcessSlotTransport.after known eff i = true)
    (addr : OperandAt off am (3 + am.tail.length) n := by intro _ _ _; kernel_rfl)
    (size : 0 < n ∧ n ≤ 64 := by decide)
    (mask : Compiled.Covers 0x8c1 (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes := by
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  obtain ⟨eff,enc,flags⟩ := op home live s
  refine ⟨ReadAlu.Form,(Compiled.outgoing off).getLsbD,tr,?_,fun _ bit => bit⟩
  exact ⟨am,3 + am.tail.length,n,eff,enc,⟨rfl,(addr.permissions ip access size).1⟩,
    fun i bit => flags _ i (outputBit bit mask)⟩

private theorem block0 (loads : LoadTransport) (stores : StoreTransport)
    (wideLoads : MovLoadTransport) (wideStores : MovStoreTransport)
    (ext : ExtendTransport) (cmp : ReadAlu.Transport) :
    Group ((memoryOffsets.drop 0).take 21) := by
  refine Group.cons (At.same (load64At wideLoads 0x1 0x48 7 (.sib 4 none 0 .none))) ?_
  refine Group.cons (At.same (storeAt stores 0x31
    (.mov_m32_imm32 (.rip 0x1fc5) (by decide) rfl rfl 0x0))) ?_
  refine Group.cons (At.same (storeAt stores 0x3b
    (.mov_m32_imm32 (.rip 0x1fbf) (by decide) rfl rfl 0x0))) ?_
  refine Group.cons (At.same (store64At wideStores 0x63 0x48 0 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x88
    (.r32Rex 0x44 (by decide) 7 (.rip 0x1f75) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0xa4
    (.r32Rex 0x44 (by decide) 6 (.rip 0x1f59) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0xbb
    (.mov_m8_imm8 (.base 6 .none) (by decide) rfl rfl 0x10))) ?_
  refine Group.cons (At.same (storeAt stores 0xd5
    (.mov_m8_r8_norex 2 (.base 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x12c
    (.mov_m32_r32 0x44 (by decide) 7 (.rip 0x1ed1) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x151 0x48 7 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x157
    (.r32Low 7 (.rip 0x305f34) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x15d 0 (.rip 0x305f2c)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (store64At wideStores 0x1b3 0x48 7 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x1df (.rip 0x201e2a) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.rip 0x201e2a) (by decide) rfl rfl 0x0,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (storeAt stores 0x1eb
    (.mov_m8_r8_norex 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x207
    (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x223 0 (.rip 0x201de6)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (store64At wideStores 0x239 0x48 0 (.base 5 (.d8 0xd0)))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x249 0x48 7 (.base 5 (.d8 0xd0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x251
    (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x26f 0 (.base 5 (.d8 0xd0))
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  exact .nil

private theorem block21 (loads : LoadTransport) (stores : StoreTransport)
    (wideLoads : MovLoadTransport) (wideStores : MovStoreTransport)
    (ext : ExtendTransport) (cmp : ReadAlu.Transport) :
    Group ((memoryOffsets.drop 21).take 21) := by
  refine Group.cons (At.same (loadAt loads 0x280
    (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x28c
    (.r32Low 0 (.rip 0x1d72) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x2a4
    (.mov_m32_r32 0x44 (by decide) 7 (.rip 0x1d59) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x2ab (.rip 0x201d5e) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.rip 0x201d5e) (by decide) rfl rfl 0x0,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (loadAt loads 0x2ce
    (.r32Rex 0x41 (by decide) 0 (.sib 12 (some 1) 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x310
    (.r32Rex 0x41 (by decide) 2 (.sib 12 (some 1) 0 (.d8 0x8)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (store64At wideStores 0x315 0x48 2 (.base 5 (.d8 0xd0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x319
    (.r32Rex 0x45 (by decide) 7 (.sib 12 (some 1) 0 (.d8 0xc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x31e
    (.mov_m8_r8_norex 0 (.rip 0x305d6c) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x335
    (.mov_m8_r8_norex 2 (.base 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x371 0x48 6 (.base 5 (.d8 0xd0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x3b0
    (.r32Rex 0x44 (by decide) 7 (.rip 0x305cda) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x3b7 (.rip 0x305cd2) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.rip 0x305cd2) (by decide) rfl rfl 0x81,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (extendAt ext 0x3f8 0 (.rip 0x201c11)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x466
    (.r32Low 1 (.rip 0x1b98) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x490 1 (.sib 7 (some 0) 0 .none)
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x44 (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x499
    (.mov_m8_r8_rex 0x47 (by decide) 1 (.sib 10 (some 8) 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x4a7
    (.mov_m32_r32_low 1 (.rip 0x1b57) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x4c0 1 (.rip 0x201b48)
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x44 (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x4fd
    (.r32Rex 0x44 (by decide) 4 (.rip 0x1afc) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x53c 0 (.sib 0 (some 11) 0 .none)
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x42 (by decide) rfl rfl))) ?_
  exact .nil

private theorem block42 (loads : LoadTransport) (stores : StoreTransport)
    (wideLoads : MovLoadTransport) (wideStores : MovStoreTransport)
    (ext : ExtendTransport) (cmp : ReadAlu.Transport) :
    Group ((memoryOffsets.drop 42).take 21) := by
  refine Group.cons (At.same (storeAt stores 0x541
    (.mov_m32_r32 0x42 (by decide) 0 (.sib 1 (some 10) 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x585
    (.r32Rex 0x46 (by decide) 5 (.sib 2 (some 11) 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x589
    (.mov_m32_r32 0x46 (by decide) 5 (.sib 1 (some 10) 0 (.d8 0xc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x591
    (.mov_m32_r32 0x42 (by decide) 3 (.sib 1 (some 10) 0 (.d8 0x8)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x5b8
    (.mov_m32_r32_low 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x5be
    (.mov_m32_r32_low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x5c4
    (.mov_m32_r32 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x5d0
    (.r32Low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x5e4
    (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x5e8
    (.r32Low 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x614 5 (.sib 2 (some 11) 0 .none)
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x46 (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x619
    (.mov_m32_r32 0x46 (by decide) 4 (.sib 1 (some 10) 0 (.d8 0x4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x62e
    (.mov_m32_r32_low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x649
    (.r32Low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (store64At wideStores 0x651 0x4c 5 (.base 5 (.d8 0xc8)))) ?_
  refine Group.cons (At.same (store64At wideStores 0x655 0x4c 1 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (store64At wideStores 0x662 0x48 2 (.base 5 (.d8 0xb8)))) ?_
  refine Group.cons (At.same (storeAt stores 0x666
    (.mov_m32_r32 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x68f (.base 5 (.d8 0xb8)) 8
    (fun _ _ _ => ⟨_,.cmp_r64_m64 0x4c (by decide) 3 (.base 5 (.d8 0xb8)) (by decide) rfl rfl,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x6aa 0x4c 4 (.base 5 (.d8 0xc8)))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x6ae (.sib 8 (some 2) 0 .none) 1
    (fun _ _ _ => ⟨_,.cmp_m8_r8_rex 0x45 (by decide) 4 (.sib 8 (some 2) 0 .none) (by decide) rfl rfl,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  exact .nil

private theorem block63 (loads : LoadTransport) (stores : StoreTransport)
    (wideLoads : MovLoadTransport) (ext : ExtendTransport)
    (cmp : ReadAlu.Transport) :
    Group ((memoryOffsets.drop 63).take 21) := by
  refine Group.cons (At.same (cmpAt cmp 0x6b4 (.base 5 (.d8 0xc8)) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0x0,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (extendAt ext 0x6c0 0 (.sib 9 (some 2) 0 .none)
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x45 (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x6c5 (.sib 10 (some 2) 0 .none) 1
    (fun _ _ _ => ⟨_,.cmp_r8_m8_rex 0x45 (by decide) 0 (.sib 10 (some 2) 0 .none) (by decide) rfl rfl,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x6e0 0x4c 1 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x6f2
    (.r32Low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x6f5
    (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x6fe (.base 5 (.d8 0xc8)) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0x0,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x70e 0x48 2 (.base 5 (.d8 0xb8)))) ?_
  refine Group.cons (At.same (storeAt stores 0x73b
    (.mov_m8_r8_rex 0x43 (by decide) 2 (.sib 12 (some 8) 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x756 2 (.sib 9 (some 13) 0 (.d8 0xff))
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x43 (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x78f 0x4c 1 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x793
    (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x7aa
    (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x7b1
    (.mov_m32_r32 0x44 (by decide) 4 (.rip 0x1848) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x7b8 0x4c 0 (.base 5 (.d8 0xb8)))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x7cd 0x4c 1 (.base 5 (.d8 0xc8)))) ?_
  refine Group.cons (At.same (storeAt stores 0x7d1
    (.mov_m8_r8_rex 0x45 (by decide) 1 (.sib 8 (some 2) 0 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x7d7
    (.r32Low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (load64At wideLoads 0x7df 0x4c 1 (.base 5 (.d8 0xc0)))) ?_
  refine Group.cons (At.same (loadAt loads 0x851
    (.r32Low 0 (.base 7 (.d8 0x8)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0x85e (.base 7 .none) 4
    (fun _ _ _ => ⟨_,.cmp_m32_imm8 (.base 7 .none) (by decide) rfl rfl 0x7,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  exact .nil

private theorem block84 (loads : LoadTransport) (stores : StoreTransport)
    (ext : ExtendTransport) (cmp : ReadAlu.Transport) :
    Group ((memoryOffsets.drop 84).take 21) := by
  refine Group.cons (At.same (loadAt loads 0x87c
    (.r32Rex 0x41 (by decide) 6 (.base 15 (.d8 0xc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0x8b2
    (.mov_m32_r32_low 2 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x8b5
    (.r32Rex 0x45 (by decide) 4 (.base 15 (.d8 0x4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x8f1 6 (.base 3 .none)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x91d
    (.r32Rex 0x41 (by decide) 0 (.base 15 .none) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x92f 6 (.sib 1 (some 0) 2 (.d8 0xb))
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x95a
    (.r32Rex 0x41 (by decide) 6 (.base 15 (.d8 0xc)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0x97f 6 (.base 3 .none)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (loadAt loads 0x9bd
    (.r32Low 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0xa12 1 (.base 7 .none)
    (.rex 0xb6 1 (.inl ⟨rfl,rfl⟩) 0x44 (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0xa66 (.base 7 .none) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.base 7 .none) (by decide) rfl rfl 0x9f,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (cmpAt cmp 0xa88 (.base 7 .none) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.base 7 .none) (by decide) rfl rfl 0x90,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (cmpAt cmp 0xa9a (.base 7 .none) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.base 7 .none) (by decide) rfl rfl 0x8f,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (extendAt ext 0xab0 1 (.base 7 .none)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (cmpAt cmp 0xad5 (.base 7 .none) 1
    (fun _ _ _ => ⟨_,.cmp_m8_imm8 (.base 7 .none) (by decide) rfl rfl 0xa0,by
      intro known j hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl⟩))) ?_
  refine Group.cons (At.same (extendAt ext 0xbb0 0 (.base 3 .none)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0xbb8
    (.mov_m32_imm32 (.base 5 (.d8 0xd2)) (by decide) rfl rfl 0x3030755c))) ?_
  refine Group.cons (At.same (extendAt ext 0xbcb 1 (.sib 1 (some 2) 0 .none)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0xbcf
    (.mov_m8_r8_norex 1 (.base 5 (.d8 0xd6)) (by decide) rfl rfl))) ?_
  refine Group.cons (At.same (extendAt ext 0xbd5 0 (.sib 0 (some 2) 0 .none)
    (.plain 0xb6 1 (.inl ⟨rfl,rfl⟩) rfl rfl))) ?_
  refine Group.cons (At.same (storeAt stores 0xbd9
    (.mov_m8_r8_norex 0 (.base 5 (.d8 0xd7)) (by decide) rfl rfl))) ?_
  exact .nil

theorem memorySites (loads : LoadTransport) (stores : StoreTransport)
    (wideLoads : MovLoadTransport) (wideStores : MovStoreTransport)
    (ext : ExtendTransport) (cmp : ReadAlu.Transport) : MemorySites :=
  (block0 loads stores wideLoads wideStores ext cmp).append (
    (block21 loads stores wideLoads wideStores ext cmp).append (
    (block42 loads stores wideLoads wideStores ext cmp).append (
    (block63 loads stores wideLoads ext cmp).append (
    (block84 loads stores ext cmp)))))

end JobChannel.HTTPS.Agent.ProcessCore.Sites.Memory
