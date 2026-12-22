import Kernel.Proofs.NicBarEmptyAddress
import Kernel.Proofs.NicBarHeaderBranch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Empty
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (Output)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def owner (r : Regs) := Vector.set r 1 (Header.lowBit r[1])
def shifted (r : Regs) := Vector.set (owner r) 0 ((((owner r)[0]).setWidth 32 >>> 4).setWidth 64)
def compared (r : Regs) := Vector.set (shifted r) 0 (Header.lowBit (shifted r)[0])
abbrev different (r : Regs) := r[0].toNat / 16 % 2 ≠ r[1].toNat % 2
def dest (r : Regs) : Addr := if different r then 0x208ed0 else 0x209407

omit [Kernel.Proofs.NetworkConfig] in
theorem compared_keep (r : Regs) : KeepsRegs [0,1] r (compared r) := by
  intro n hn ne
  simp at ne
  simp (disch := omega) only [compared,shifted,owner,Vector.getElem_set_ne]

omit [Kernel.Proofs.NetworkConfig] in
theorem compared_ax (r : Regs) : (compared r)[0].toNat = r[0].toNat / 16 % 2 := by
  simp only [compared,shifted,owner,Header.lowBit_nat,Vector.getElem_set_self,
    Vector.getElem_set_ne _ _ (show 1 ≠ 0 by decide),BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem compared_cx (r : Regs) : (compared r)[1].toNat = r[1].toNat % 2 := by
  simp only [compared,shifted,owner,Vector.getElem_set_ne _ _ (show 0 ≠ 1 by decide),
    Vector.getElem_set_self,Header.lowBit_nat]

omit [Kernel.Proofs.NetworkConfig] in
theorem compared_branch (r : Regs) :
    condHolds 5 (cmpSpec ((compared r)[0].setWidth 32) ((compared r)[1].setWidth 32)) =
      true ↔ different r := by
  rw [neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne]
  have eq (a b : BitVec 32) : (a = b) ↔ a.toNat = b.toNat :=
    ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  unfold different Ne
  rw [eq,BitVec.toNat_setWidth,BitVec.toNat_setWidth,compared_ax,compared_cx]
  omega

variable {v : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {x : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem maskGuard (ip : v.pc = 0x2093f6) :
    Guard 3 v (Output 0x2093ff (compared v.regs) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  let a : View := ⟨0x2093f6,v.regs,v.flags,v.ram⟩
  refine .issue (mark _ _ _ (payloadSite ip2093f6 (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let f := ((PrepMap.and32Imm8 0xe1 1).eval a q).flags
  change Guard 2 ⟨0x2093f9,owner v.regs,f,v.ram⟩ _
  refine .issue (mark _ _ _ (payloadSite ip2093f9 (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun t => ?_
  let b : View := ⟨0x2093f9,owner v.regs,f,v.ram⟩
  let g := ((FsRecovery.Inode.shr32 0xe8 4).eval b t).flags
  change Guard 1 ⟨0x2093fc,shifted v.regs,g,v.ram⟩ _
  exact .issue (mark _ _ _ (payloadSite ip2093fc (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil)
      fun _ => .done ⟨rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem compareGuard (ip : v.pc = 0x2093f6) :
    Guard 4 v (fun u => Output 0x209401 (compared v.regs) v.ram u ∧
      (condHolds 5 (StatusFlags.ofRFLAGS u.flags) = true ↔ different v.regs)) := by
  apply (maskGuard ip).bind (m := 1)
  rintro u ⟨pc,regs,ram⟩
  refine .issue (mark _ _ _ (payloadSite ip2093ff (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) pc trivial (fun _ => .nil)
      fun _ => .done ⟨⟨?_,regs,ram⟩,?_⟩
  · exact congrArg (fun a : Addr => a+2) pc
  · change condHolds 5 (StatusFlags.ofRFLAGS
      ((cmpSpec (u.regs[0].setWidth 32) (u.regs[1].setWidth 32)).store u.flags)) = true ↔ _
    rw [StatusFlags.ofRFLAGS_store,regs]
    exact compared_branch v.regs

omit [Kernel.Proofs.NetworkConfig] in
theorem branchGuard (ip : v.pc = 0x209401) :
    PC.Guard 1 v (LoaderBoundary.KeepsDirection v
      (Output (if condHolds 5 (StatusFlags.ofRFLAGS v.flags) then 0x208ed0 else 0x209407)
        v.regs v.ram)) := by
  apply payloadAt ip
  have target : 0x209401#64 + 6 + (0xfffffac9#32).signExtend 64 = 0x208ed0 := by decide +kernel
  refine .issue (payloadSite ip209401 (by decide) (by decide)) rfl ?_ (fun _ => .nil)
    fun _ => .done ⟨⟨?_,rfl,rfl⟩,rfl⟩
  · intro _
    change (0x209401#64 + 6 + (0xfffffac9#32).signExtend 64).toNat < 2^30
    rw [target]
    decide
  · exact congrArg (fun a : Addr =>
      if condHolds 5 (StatusFlags.ofRFLAGS v.flags) then a else 0x209407) target

structure Test (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends GroupSpan w e sig i x j y where
  next : y.cpu.RIP = dest x.cpu.GPR
  regs : y.cpu.GPR = compared x.cpu.GPR
  branch : ∃ t s o, i+4 ≤ t ∧ j = t+1 ∧ Span e sig (NicExec.Quiet w e sig) i x t s ∧
    s.cpu.CPL = 0 ∧ s.cpu.RIP = 0x209401 ∧ s.cpu.GPR = compared x.cpu.GPR ∧ Edge e sig t s y o

theorem testPlan (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = 0x2093f6) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 5 i x (Test w e sig i x) := by
  have cert := compareGuard (v := view x) ip
  apply (groupRegisters (sig := sig) (i := i) he ready cert.direction
    (fun _ out => out.1.2.2)).history.bind (m := 1)
  rintro k a ⟨_,lo,part,u,⟨⟨atJump,regs,_⟩,cond⟩,mt⟩
  have addr := mt.pc.trans atJump
  have values : a.cpu.GPR = compared x.cpu.GPR := mt.regs.trans regs
  have taken : condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) = true ↔ different x.cpu.GPR := by
    rw [mt.flags]
    exact cond
  have branch := branchGuard (v := view a) addr
  have target : (if condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) then 0x208ed0 else 0x209407 : Addr) =
      dest x.cpu.GPR := by
    unfold dest
    by_cases yes : different x.cpu.GPR
    · rw [ite_eq_left (taken.mpr yes),ite_eq_left yes]
    · rw [ite_eq_right (fun p => yes (taken.mp p)),ite_eq_right yes]
  rw [target] at branch
  apply (Header.captureBranch (sig := sig) (i := k) he part.ready branch).weaken
  intro j y out
  obtain ⟨t,s,o,le,rfl,path,same,priv,edge⟩ := out.last
  exact ⟨part.trans out.toGroupSpan,out.next,out.regs.trans values,
    t,s,o,Nat.le_trans lo le,rfl,part.path.trans path,priv,same.pc.trans addr,
    same.regs.trans values,edge⟩

end Kernel.Proofs.Direct.NicBar.Empty
