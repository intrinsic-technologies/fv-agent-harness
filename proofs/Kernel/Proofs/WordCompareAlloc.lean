import Kernel.Proofs.WordCompareScan

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem ip203cd0 : Site 0x203cd0 (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip203cd3 : Site 0x203cd3 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip203cd5 : Site 0x203cd5 (Form.call 0xffffe446) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202120 : Site 0x202120 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202121 : Site 0x202121 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202124 : Site 0x202124 (Form.signed32 0x48 0xc0 0xffffffe8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20212b : Site 0x20212b (Form.cmp32 0xfe 31) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20212e : Site 0x20212e (Form.jcc 7 0x23) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202130 : Site 0x202130 (Form.move32 0xf1) :=
  ⟨Form.move32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202132 : Site 0x202132
    (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202153 : Site 0x202153 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202154 : Site 0x202154 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

theorem ip202158 : Site 0x202158 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202159 : Site 0x202159 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

def saved (x : View) : Ram :=
  memStore (memStore x.ram 0x123fec8 (0x203cda#64)) 0x123fec0 x.regs[5]

structure Entry (p : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x202140
  arg : y.regs[7] = procAddr p
  ax : y.regs[0] = -24
  cx : y.regs[1] = 0
  sp : y.regs[4] = 0x123fec0
  regs : KeepsRegs [0,1,4,5,6,7] x.regs y.regs
  ram : y.ram = saved x

structure Post (p : Fin 16) (x z : View) : Prop where
  pc : z.pc = 0x203cda
  ax : z.regs[0] = firstFree x.ram (procAddr p) 0 32
  sp : z.regs[4] = 0x123fed0
  regs : KeepsRegs [0,1,6,7] x.regs z.regs
  ram : z.ram = saved x

variable {p : Fin 16} {x y z : View}

theorem untouched (x : View) (p : Fin 16) {i : Nat} (hi : i < 32) :
    memLoad (saved x) (cell p i) 16 = memLoad x.ram (cell p i) 16 := by
  have bound := cell_nat p hi
  unfold saved
  rw [read_past,read_past] <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

theorem unchanged (x : View) (p : Fin 16) {i : Nat} (k : Nat) (hi : i+k ≤ 32) :
    cost (saved x) p i k = cost x.ram p i k ∧
    firstFree (saved x) (procAddr p) i k = firstFree x.ram (procAddr p) i k := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨len,value⟩ := ih (i := i+1) (by omega)
    have rd := untouched x p (i := i) (by omega)
    constructor
    · rw [cost,cost,rd,len]
    · unfold cell bump at rd
      rw [firstFree,firstFree,rd,value]

theorem finish (e : Entry p x y) (sp : x.regs[4] = 0x123fed0)
    (h : Found y (firstFree x.ram (procAddr p) 0 32) z) {addr : Addr}
    (pop : Site addr (Form.pop 0x5d)) (ret : Site (addr+1) Form.ret) (ip : z.pc = addr) :
    Cert 2 z (Post p x) := by
  have rsp : z.regs[4] = 0x123fec0 := (h.regs 4 (by decide) (by decide)).trans e.sp
  have ram := h.ram.trans e.ram
  apply Cert.atPc ip
  slot_step pop with [rsp]
  · slot_guard []
  refine Cert.retTo ret 0x203cda (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · direct_readback [ram,saved]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,ram⟩
  · simp [h.ax]
  · simp
  · intro j hj free
    by_cases a : j = 4
    · subst j; simp [sp]
    by_cases b : j = 5
    · subst j; direct_readback [ram,saved]
    have keep : j ∉ [0,1,4,5,6,7] := by simp at free; simp [free,a,b]
    have kz : j ∉ [0,1] := by simp at free; simp [free]
    simpa [Ne.symm a,Ne.symm b] using (h.regs j hj kz).trans (e.regs j hj keep)

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc
