import Kernel.Proofs.SlotModel
import X86Proofs.Instructions.Push.Generated.Imm8.Step
import X86Proofs.Instructions.Push.Generated.Imm32.Step
import X86Proofs.Instructions.Push.Generated.M.Step
import X86Proofs.Instructions.Cld.Generated.Flags.Step
import X86Proofs.Program.ReadWrite.Rflags

namespace Kernel.Proofs.Direct.SlotModel.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

irq_rule X86Proofs.push_imm8_step
irq_rule X86Proofs.push_imm32_step
irq_rule X86Proofs.push_m64_step
irq_rule X86Proofs.cld_step

def pushImm8 (v : BitVec 8) : Form where
  bytes := 0x6a :: immBytes 8 v
  book := record 2 .push (fun _ => false)
  guard x := Inside Workspace (x.sp-8) 8
  eval x _ := ⟨x.pc+2,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (v.signExtend 64)⟩

theorem pushImm8_ok (v : BitVec 8) : Verified (pushImm8 v) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.push_imm8_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl rfl v (encodedAt h hc) hc.low (CpuInput.writable h g)
  refine ⟨g,_,step,rfl,rfl,advancePC h.armed.ready _,merge64 s.GPR 4 (pushAddr s),
    rfl,?_,.memory "store"⟩
  rw [afterStep_push_external]
  exact bus_write s.external (pushAddr s) (v.signExtend 64)

theorem pushImm8_local (v : BitVec 8) : Local (pushImm8 v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def pushImm32 (v : BitVec 32) : Form where
  bytes := 0x68 :: immBytes 32 v
  book := record 5 .push (fun _ => false)
  guard x := Inside Workspace (x.sp-8) 8
  eval x _ := ⟨x.pc+5,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (v.signExtend 64)⟩

theorem pushImm32_ok (v : BitVec 32) : Verified (pushImm32 v) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.push_imm32_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl rfl v (encodedAt h hc) hc.low (CpuInput.writable h g)
  refine ⟨g,_,step,rfl,rfl,advancePC h.armed.ready _,merge64 s.GPR 4 (pushAddr s),
    rfl,?_,.memory "store"⟩
  rw [afterStep_push_external]
  exact bus_write s.external (pushAddr s) (v.signExtend 64)

theorem pushImm32_local (v : BitVec 32) : Local (pushImm32 v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def cld : Form where
  bytes := [0xfc]
  book := record 1 .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+1,x.regs,Runtime.setSlice x.flags 10 1 0,.none⟩

theorem cld_ok : Verified cld := by
  intro inst _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.cld_step s h.armed [] (by simp) (by decide)
    rfl rfl (encodedAt h hc) hc.low
  refine ⟨trivial,_,step,rfl,?_,advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩
  simp only [fixedPart,afterStep,finishStep,writeResult,Operand.write_df,afterFetches,
    beforeFetch,resetStepFields,clearDirectionFlag_clearStatusFlags_setSlice_df]

theorem cld_local : Local cld :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def pushRip (d : BitVec 32) : Form where
  bytes := 0xff :: (AddrMode.rip d).modrm 6 :: (AddrMode.rip d).tail
  book s := residue (stackAccess (callFrom true (afterFetches (beforeFetch s) 7)
    (BitVec.add s.RIP 6#64)))
  guard x := Inside Inputs (x.pc+6+d.signExtend 64) 8 ∧ Inside Workspace (x.sp-8) 8
  eval x _ := ⟨x.pc+6,x.put 4 (x.sp-8),x.flags,
    .store (x.sp-8) (memLoad x.ram (x.pc+6+d.signExtend 64) 64)⟩

theorem push_read_external {σ : Type} [PhysicalMemory σ] (s : X86.State σ) (k : Nat) (next v : Addr) :
    (afterStep s k fun t => pushState (callFrom true t next) v).external =
      memStore s.external (pushAddr s) v := rfl

theorem push_read_bus (s : BusCpu) (k : Nat) (next a : Addr)
    (low : a.toNat + 8 ≤ 2^30) :
    (afterStep s k fun t => pushState (callFrom true t next)
      ((Operand.mem a : Operand 64).read s)).external =
      (Write.store (pushAddr s) (memLoad s.external.ram a 64)).bus s.external := by
  rw [push_read_external]
  have eq : (Operand.mem a : Operand 64).read s = memLoad s.external.ram a 64 :=
    BusMemory.load_ram s.external a 64 low
  exact (congrArg (fun v : Addr => memStore s.external (pushAddr s) v) eq).trans
    (bus_write _ _ _)

theorem pushRip_ok (d : BitVec 32) : Verified (pushRip d) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.push_m64_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl rfl (.rip d) (by trivial)
    (AddrContext.legacy s.DS (.rip d) rfl rfl).toSeg (encodedAt h hc) hc.low
    (CpuInput.readable h g.1) (CpuInput.writable h g.2)
  refine ⟨g.2,_,step,rfl,rfl,advancePC h.armed.ready _,merge64 s.GPR 4 (pushAddr s),rfl,?_,.rmw⟩
  exact push_read_bus s 6 (BitVec.add s.RIP 6#64) ((project s).pc+6+d.signExtend 64) g.1.1

theorem pushRip_local (d : BitVec 32) : Local (pushRip d) := by
  apply local_of_mem
  intro x m fr g
  have rd := fr.load (a := x.pc+6+d.signExtend 64) (n := 64) g.1
  refine ⟨g,fun _ => ?_⟩
  simp only [pushRip,rd,View.put,View.sp,View.reg]

end Kernel.Proofs.Direct.SlotModel.Form
