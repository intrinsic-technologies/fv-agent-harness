import Harness.Proofs.HelperSitesMemory
import Harness.Proofs.HelperSitesRegister
import Harness.Proofs.HelperSitesReturn

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace HelperSites
variable {r : KernelRun} {k t : Nat}

theorem forward (p : Horizon r k t) (stack : StackStep) (alu : RegAluSteps)
    (tests : RegLogicSteps) (jcc : JccRel8Step) (jmp : JmpRel8Step)
    (loads : LoadForms) (stores : StoreSteps) : MoveForwardSites r t where
  at3f := save p stack 0x3f (Ops.pinned3f (σ := Slot.Mem) (by decide))
  at40 := move p 0x40 0xe5 (Ops.pinned40 (σ := Slot.Mem) (by decide))
  at43 := move p 0x43 0xf8 (Ops.pinned43 (σ := Slot.Mem) (by decide))
  at46 := arithmetic p alu 0x46 (.cmp_r64_r64 0x48 0xf7 (by decide) (by decide))
    (Ops.pinned46 (σ := Slot.Mem) (by decide))
    (fun known => FlagSet.cfZf (known := regAluFlags false known) rfl rfl)
  at49 := branch p jcc 0x49 3 0x19 (Ops.pinned49 (σ := Slot.Mem) (by decide))
  at4b := logic p tests 0x4b (fun _ _ => .test_r64_r64 0x48 0xd2 (by decide) (by decide))
    (Ops.pinned4b (σ := Slot.Mem) (by decide))
    (fun known => FlagSet.zf (known := logicKnown known) rfl)
  at4e := branch p jcc 0x4e 4 0x30 (Ops.pinned4e (σ := Slot.Mem) (by decide))
  at50 := logic p tests 0x50 (fun _ _ => .xor_r32_r32 0xc9 (by decide))
    (Ops.pinned50 (σ := Slot.Mem) (by decide))
  at52 := loadByte p loads
  at56 := storeByte p stores
  at5a := arithmetic p alu 0x5a (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide))
    (Ops.pinned5a (σ := Slot.Mem) (by decide))
  at5d := arithmetic p alu 0x5d (.cmp_r64_r64 0x48 0xca (by decide) (by decide))
    (Ops.pinned5d (σ := Slot.Mem) (by decide))
    (fun known => FlagSet.zf (known := regAluFlags false known) rfl)
  at60 := branch p jcc 0x60 5 0xf0 (Ops.pinned60 (σ := Slot.Mem) (by decide))
  at62 := jump p jmp 0x62 0x1c (Ops.pinned62 (σ := Slot.Mem) (by decide))

theorem moveDone (p : Horizon r k t) (stack : StackStep) (returns : RetStep) :
    MoveBackSites r t where
  at80 := restore p stack 0x80 (Ops.pinned80 (σ := Slot.Mem) (by decide))
  at81 := ret p returns 0x81 (Ops.pinned81 (σ := Slot.Mem) (by decide))

theorem clock (p : Horizon r k t) (stack : StackStep) (returns : RetStep)
    (calls : CallRelStep) (moves : RegMove.Transport) (alu : RegAluSteps)
    (tests : RegLogicSteps) (jcc : JccRel8Step) (jmp : JmpRel8Step)
    (mul : ImulLoadImmStep) (add : ReadAlu.AddR64M64) : NowNsSites r t where
  at164 := save p stack 0x164 (Ops.pinned164 (σ := Slot.Mem) (by decide))
  at165 := move p 0x165 0xe5 (Ops.pinned165 (σ := Slot.Mem) (by decide))
  at168 := arithmetic p alu 0x168
    (.sub_r64_imm8 0x48 0xec 0x10 (by decide) (by decide) (by decide))
    (Ops.pinned168 (σ := Slot.Mem) (by decide))
  at16c := setup p moves 0x16c
    (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
    (Ops.pinned16c (σ := Slot.Mem) (by decide))
  at170 := call p calls 0x170 0xf3 (Ops.pinned170 (σ := Slot.Mem) (by decide))
  at175 := logic p tests 0x175 (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))
    (Ops.pinned175 (σ := Slot.Mem) (by decide))
    (fun known => FlagSet.sf (known := logicKnown known) rfl)
  at178 := branch p jcc 0x178 8 0xe (Ops.pinned178 (σ := Slot.Mem) (by decide))
  at17a := seconds p mul
  at182 := nanoseconds p add
  at186 := jump p jmp 0x186 2 (Ops.pinned186 (σ := Slot.Mem) (by decide))
  at188 := logic p tests 0x188 (fun _ _ => .xor_r32_r32 0xc0 (by decide))
    (Ops.pinned188 (σ := Slot.Mem) (by decide))
  at18a := arithmetic p alu 0x18a
    (.add_r64_imm8 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
    (Ops.pinned18a (σ := Slot.Mem) (by decide))
  at18e := restore p stack 0x18e (Ops.pinned18e (σ := Slot.Mem) (by decide))
  at18f := ret p returns 0x18f (Ops.pinned18f (σ := Slot.Mem) (by decide))

theorem clockEntry (p : Horizon r k t) (stack : StackStep) (moves : RegMove.Transport) :
    ClockSystemSites r t where
  at268 := save p stack 0x268 (Ops.pinned268 (σ := Slot.Mem) (by decide))
  at269 := move p 0x269 0xe5 (Ops.pinned269 (σ := Slot.Mem) (by decide))
  at26c := move p 0x26c 0xfe (Ops.pinned26c (σ := Slot.Mem) (by decide))
  at26f := setup p moves 0x26f (.mov_r32_imm32 0xbf (by decide) 1)
    (Ops.pinned26f (σ := Slot.Mem) (by decide))
  at274 := setup p moves 0x274 (.mov_r32_imm32 0xb8 (by decide) 0x20)
    (Ops.pinned274 (σ := Slot.Mem) (by decide))

theorem clockReturn (p : Horizon r k t) (stack : StackStep) (returns : RetStep) :
    ClockResumeSites r t where
  at27b := restore p stack 0x27b (Ops.pinned27b (σ := Slot.Mem) (by decide))
  at27c := ret p returns 0x27c (Ops.pinned27c (σ := Slot.Mem) (by decide))

end HelperSites

theorem ackHelpersOf (stack : StackStep) (returns : RetStep) (calls : CallRelStep)
    (moves : RegMove.Transport) (alu : RegAluSteps) (tests : RegLogicSteps)
    (jcc : JccRel8Step) (jmp : JmpRel8Step) (loads : LoadForms) (stores : StoreSteps)
    (mul : ImulLoadImmStep) (add : ReadAlu.AddR64M64) : AckHelpers := by
  intro r k t p _
  exact ⟨HelperSites.pollAck p calls,
    HelperSites.forward p stack alu tests jcc jmp loads stores,
    HelperSites.moveDone p stack returns,
    HelperSites.clock p stack returns calls moves alu tests jcc jmp mul add,
    HelperSites.clockEntry p stack moves,
    HelperSites.clockReturn p stack returns⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
