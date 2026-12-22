import Kernel.Proofs.ProcRecoveryValidateEnter
import Kernel.Proofs.ProcRecoverySrcBoot

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Nested (s src info target next : Addr) (x y : View) : Prop where
  pc : y.pc = target
  sp : y.regs[4] = s+24
  bp : y.regs[5] = s+144
  error : y.regs[3] = negEnoexec
  r13 : y.regs[13] = info
  r15 : y.regs[15] = src
  mem : y.ram = memStore (initial s x) (s+24) next

structure Copy (s src info a : Addr) (x y : View) : Prop
    extends Nested s src info 0x206e60 0x205f7e x y where
  di : y.regs[7] = elfEhdrAddr
  si : y.regs[6] = a
  dx : y.regs[2] = 64

structure Ramfs (s src info : Addr) (x y : View) : Prop
    extends Nested s src info 0x203380 0x205f42 x y where
  di : y.regs[7] = (elfSrcIno x.ram src).setWidth 64
  si : y.regs[6] = 0
  dx : y.regs[2] = elfEhdrAddr
  cx : y.regs[1] = 64

variable {s ret src info target next : Addr} {x y : View}
variable {w : InitialWorld} {r : RoleLoader.Role}

theorem Nested.fetch (c : Nested s src info target next x y) :
    memLoad y.ram (s+24) 64 = next := by rw [c.mem,word64_at]

theorem Nested.frame (h : Caller s ret src info x) (c : Nested s src info target next x y) :
    Frame (Table.keep s) (initial s x) y.ram := by
  have := h.high
  have e : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  rw [c.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
    fun _ k l u => k ⟨by omega,by omega⟩

theorem Caller.area (h : Caller s ret src info x) : Inside (Window src.toNat 24) src 24 :=
  ⟨h.input.1,h.input.2.1,fun _ l u => ⟨l,u⟩⟩

theorem copyArgs (h : Caller s ret src info x) (a : Selected s src info x y)
    (d : Source.Module w r src x.ram) : Cert 11 y (Copy s src info r.source x) := by
  have pc : y.pc = 0x205f4d := by rw [a.pc,ite_eq_left d.kind]
  have st : Table.Stack s y := ⟨a.sp,h.low,h.high⟩
  have pa : memLoad y.ram (src + 8#64) 64 = r.source := by
    rw [a.mem]
    exact (h.descriptorFrame.load (n := 64) (h.area.sub 8 8 (by decide))).trans d.pa
  have choose : r.source >>> 32 = 0 := Form.high_zero _ (by have := r.bounds; omega)
  apply Cert.atPc pc
  direct_step ip205f4d
  wide_step ip205f50
  · rw [a.di]; exact h.input.sub 8 8 (by decide)
  direct_step ip205f54
  reg_step ip205f57 with [a.di,pa,choose]
  reg_step ip205f5b with [choose]
  reg_step ip205f65 with [choose]
  reg_step ip205f68 with [choose]
  reg_step ip205f6b with [choose]
  direct_step ip205f6f
  direct_step ip205f74
  direct_call ip205f79 to 0x206e60 return 0x205f7e
  · rw [st.slot]; exact st.store
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simp [st.slot]
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simp
  · simp [a.mem,st.slot]
  · simp [elfEhdrAddr]
  · simp <;> rfl
  · simp

theorem prepare (h : Caller s ret src info x) (d : Source.Module w r src x.ram) :
    Cert 25 x (Copy s src info r.source x) := by
  have len : 64 ≤ (elfSrcSize x.ram src).toNat := by rw [d.size]; exact d.image.elf.1
  exact (enter h len).bind (m := 11) fun _ a => copyArgs h a d

theorem ramfsArgs (h : Caller s ret src info x) (a : Selected s src info x y)
    (k : elfSrcKind x.ram src ≠ 0) : Cert 6 y (Ramfs s src info x) := by
  have pc : y.pc = 0x205f2b := by rw [a.pc,ite_eq_right k]
  have st : Table.Stack s y := ⟨a.sp,h.low,h.high⟩
  have ino : memLoad y.ram (src + 4#64) 32 = elfSrcIno x.ram src := by
    rw [a.mem]
    exact h.descriptorFrame.load (n := 32) (h.area.sub 4 4 (by decide))
  apply Cert.atPc pc
  direct_step ip205f2b
  direct_step ip205f2e
  · rw [a.di]; exact h.input.sub 4 4 (by decide)
  direct_step ip205f31
  direct_step ip205f36
  direct_step ip205f3b
  direct_call ip205f3d to 0x203380 return 0x205f42
  · rw [st.slot]; exact st.store
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simp [st.slot]
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.di
  · simp [a.mem,st.slot]
  · simp [a.di,ino]
  · simp [Form.xor_self]
  · simp [elfEhdrAddr]
  · simp

theorem ramfs (h : Caller s ret src info x) (len : 64 ≤ (elfSrcSize x.ram src).toNat)
    (k : elfSrcKind x.ram src ≠ 0) : Cert 20 x (Ramfs s src info x) :=
  (enter h len).bind (m := 6) fun _ a => ramfsArgs h a k

theorem readStatus (pc : x.pc = 0x205f42) :
    Cert (if x.regs[0] = 64 then 2 else 3) x (fun y =>
      y.pc = (if x.regs[0] = 64 then 0x205f7e else 0x206198) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have eq (v : Addr) : condHolds 4#4 (cmpSpec v 64#64) = (v == 64#64) := by
    change condHolds 4 (cmpSpec v 64) = (v == 64)
    rw [condHolds_4,cmpSpec_ZF]
  apply Cert.atPc pc
  by_cases full : x.regs[0] = 64
  · rw [ite_eq_left full,ite_eq_left full]
    direct_step ip205f42
    direct_jcc ip205f46 to 0x205f7e else 0x205f48
    exact .done ⟨by simp [eq,full],rfl,rfl⟩
  · rw [ite_eq_right full,ite_eq_right full]
    direct_step ip205f42
    direct_jcc ip205f46 to 0x205f7e else 0x205f48
    have branch : (if condHolds 4#4 (cmpSpec x.regs[0] 64#64) then
        0x205f7e#64 else 0x205f48#64) = 0x205f48 := by simp [eq]; exact full
    rw [branch]
    direct_jump ip205f48 to 0x206198
    exact .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Validate
