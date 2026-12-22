import Harness.Proofs.ProcessCoreCopies
import Harness.Proofs.ProcessCoreStart

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform Kernel.Spec.PageTable Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer JobChannel.Gate
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {s t origin : CPU} {d : Pipe} {v a : BitVec 64} {known : Nat → Bool} {xs pre b : Bytes}
  {x y : PlatformState} {r : KernelRun} {j k n i : Nat} {ed : Edition}

def LowRegs (x : PlatformState) (s : CPU) :=
  ∀ i : Nat, (hi : i < 16) → x.cpu.GPR[i]'(by omega) = s.GPR[i]'(by omega)

def status (f : BitVec 64) := f &&& 0xcd5

structure Aligned (known : Nat → Bool) (x : PlatformState) (s : CPU) : Prop where
  ip : x.cpu.RIP = s.RIP
  regs : LowRegs x s
  flags : ∀ i, known i = true →
    (status x.cpu.RFLAGS).getLsbD i = (status s.RFLAGS).getLsbD i
  mem : Memory x s
  xmm : ∀ g : Fin 16, (x.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128 =
    (s.ZMM[g.val]'(by omega)).extractLsb' 0 128
  mxcsr : x.cpu.MXCSR = s.MXCSR

theorem LowRegs.arg (h : LowRegs x s) (u : BitVec 5) (lo : u.toNat < 16) :
    x.cpu.GPR[u.toNat] = gpr s u := by
  rw [h _ lo]
  change _ = (s.GPR[u.toNat]).setWidth 64
  simp

theorem Aligned.scalar_call (h : Aligned known (r.state j) s) (req : Request origin d a s pre b) :
    ProcessView.nr r.state j = scalar d.writes ∧ (r.state j).cpu.GPR[7].toNat = d.fd := by
  have ax : (r.state j).cpu.GPR[0] = gpr s 0 := h.regs.arg 0 (by decide)
  have di : (r.state j).cpu.GPR[7] = gpr s 7 := h.regs.arg 7 (by decide)
  rw [ProcessView.nr,ax,di,req.trap.number,req.trap.regs.fd]
  cases d <;> decide

private theorem status_return (f : BitVec 64) : status (returnFlags (savedFlags f)) = status f := by
  apply BitVec.eq_of_getLsbD_eq
  intro u hu
  have bits : ∀ i : Fin 64, (0xcd5#64).getLsbD i.val = true →
      (0x3c7fd7 : BitVec 64).getLsbD i.val = true ∧ (0xffffffffffff8cff : BitVec 64).getLsbD i.val = true ∧
      (2 : BitVec 64).getLsbD i.val = false ∧ i.val ≠ 16 := by decide
  simp only [status,returnFlags,savedFlags,BitVec.getLsbD_and,BitVec.getLsbD_or]
  cases h : (0xcd5#64).getLsbD u with
  | false => simp
  | true =>
    obtain ⟨one,two,three,other⟩ := bits ⟨u,hu⟩ h
    dsimp only at one two three other
    rw [getLsbD_setSlice_one _ _ _ _ other,one,two,three]
    simp

def resumed (s : CPU) (d : Pipe) (y : PlatformState) (xs : Bytes) : CPU :=
  { Virtual.returned d s y.cpu.GPR[0] xs with
    oracle := y.cpu.oracle
    GPR := Vector.ofFn fun i : Fin 32 => if i.val < 16 then y.cpu.GPR[i.val] else s.GPR[i.val] }

theorem resumed_regs : LowRegs y (resumed s d y xs) := by
  intro i hi
  simp only [resumed,Vector.getElem_ofFn,ite_eq_left hi]

theorem resumed_keep (h : LowRegs (r.state i) s) (regs : ProcessView.Registers r.state i j) :
    Keep s (resumed s d (r.state j) xs) [0,1,11] := by
  intro u miss
  by_cases lt : u.toNat < 16
  · have z : u.toNat ≠ 0 := fun e => miss (by rw [show u = 0 from BitVec.eq_of_toNat_eq e]; simp)
    have c : u.toNat ≠ 1 := fun e => miss (by rw [show u = 1 from BitVec.eq_of_toNat_eq e]; simp)
    have r11 : u.toNat ≠ 11 := fun e => miss (by rw [show u = 11 from BitVec.eq_of_toNat_eq e]; simp)
    rw [← resumed_regs.arg u lt,← h.arg u lt,regs.gpr _ lt z,ite_eq_right c,ite_eq_right r11]
  · change ((resumed s d (r.state j) xs).GPR[u.toNat]).setWidth 64 =
      (s.GPR[u.toNat]).setWidth 64
    simp only [resumed,Vector.getElem_ofFn,ite_eq_right lt]

theorem Receipt.resumed (rc : Receipt d s (r.state j).cpu.GPR[0] xs)
    (h : Aligned known (r.state i) s) (regs : ProcessView.Registers r.state i j)
    (fp : PreservedVectors (r.state i) (r.state j))
    (next : (r.state (i+1)).cpu.GPR[1] = (r.state i).cpu.RIP + 2)
    (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin a (pre.length + b.length))
    (fr : ProcessView.Frame 2 (r.state i) (r.state j)
      (Buffer (r.state i) 2 (gpr s 6).toNat (Virtual.buffer d xs).length))
    (data : BytesAt (r.state j) 2 (gpr s 6).toNat (Virtual.buffer d xs)) :
    ∃ t, Core.Return d s t (r.state j).cpu.GPR[0] xs ∧ Aligned known (r.state j) t := by
  let t := ProcessCore.resumed s d (r.state j) xs
  have ax : gpr t 0 = (r.state j).cpu.GPR[0] := (resumed_regs.arg 0 (by decide)).symm
  have response : Core.Return d s t (r.state j).cpu.GPR[0] xs :=
    rc.response req sp sep rfl ax (resumed_keep h.regs regs) rfl rfl
  refine ⟨t,response,?_,resumed_regs,?_,?_,fun g => (fp.1 g).trans (h.xmm g),
    fp.2.trans h.mxcsr⟩
  · rw [regs.ip,next,h.ip,req.trap.here.ip]
    change CoreTransfer.pc (sysOff d) + 2 = CoreTransfer.pc (sysOff d + 2)
    cases d <;> decide
  · rw [regs.flags,status_return]
    exact h.flags
  · have lim := Nat.le_trans (rc.length req).2 (request_size req).2
    have foot := Virtual.footprint (chunk := xs) req sp lim
    obtain ⟨change,bytes,_⟩ := JobChannel.Broker.Linked.Binary.Slot3.patch (s := s) (t := t)
      foot rfl rfl req.trap.here.ready
    exact h.mem.update foot fr data bytes change

end JobChannel.HTTPS.Agent.ProcessCore
