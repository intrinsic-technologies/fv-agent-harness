import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure FlagSite (pc : Addr) (v : BitVec 32) : Prop where
  code : ∃ d : BitVec 32, Encoded pc (Form.legacyStoreImm32 (.rip d) v).bytes ∧
    pc + 10 + d.signExtend 64 = 0x62a9d8

theorem publishSite : FlagSite 0x209407 1 :=
  ⟨0x4215c7,by decide +kernel,by decide +kernel⟩

def flagEffect (v : BitVec 32) (x : View) : Effect :=
  ⟨x.pc+10,x.regs,x.flags,.store 0x62a9d8 v⟩

variable {pc : Addr} {v : BitVec 32} {s t : BusCpu} {w : InitialWorld}

theorem flagAway (hw : valid w) {p : Addr} (hp : Window 0x62a9d8 4 p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  unfold Window at hp
  omega

theorem flagWritable [Bindings] (h : CpuInput s) : DataWritable s 0x62a9d8 4 := by
  have inside : Inside Inputs 0x62a9d8 4 := by direct_guard []
  have window : Inside (Window 0x62a9d8 4) 0x62a9d8 4 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨inside.1,⟨inside.2.1,fun i hi => h.present _ (inside.byte i hi)⟩,
    window.apart ?_⟩
  intro p hp hit
  have area := hp.area
  unfold BootPT.area at area
  unfold Window at hit
  omega

theorem FlagSite.text (site : FlagSite pc v) : inText pc := by
  obtain ⟨_,encoded,_⟩ := site.code
  exact encoded.1

theorem FlagSite.raw [Bindings] (site : FlagSite pc v) (h : CpuInput s) (ip : s.RIP = pc) :
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record 10 .store (fun _ => false) (eraseBus s) ∧
      Realizes s t (flagEffect v (project s)) := by
  subst pc
  obtain ⟨d,enc,dest⟩ := site.code
  let am : AddrMode := .rip d
  have ea : am.addrAt s 10 = 0x62a9d8 := dest
  have ok : am.Valid := trivial
  have len : (Form.legacyStoreImm32 am v).bytes.length = 10 := by rfl
  have low := enc.low
  rw [len] at low
  have access : DataWritable s (am.addrAt s 10) 4 := by rw [ea]; exact flagWritable h
  have step := IRQ.Library.X86Proofs.mov_m32_imm32_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl rfl am ok (AddrContext.legacy s.DS am rfl rfl).toSeg v
    (encodedAt h enc) low access
  refine ⟨_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s 10) (v.signExtend 32)).bus s.external = _
  rw [ea,BitVec.signExtend_eq]
  rfl

end Kernel.Proofs.Direct.NicExec
