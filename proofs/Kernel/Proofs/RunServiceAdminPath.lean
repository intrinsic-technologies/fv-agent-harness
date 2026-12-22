import Kernel.Proofs.FlowCertAdminLoops
import Kernel.Proofs.RunServiceRam

namespace Kernel.Proofs.Direct.RunService
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive AdminPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → AdminPath 0 x Q
  | issue {n x Q pc op} : SafeSite x pc op → x.pc = pc → op.guard x →
      (∀ sample m, Frame RxRegion m ((op.eval x sample).write.ram m)) →
      (∀ sample, AdminPath n ((op.eval x sample).apply x) Q) → AdminPath (n+1) x Q

namespace AdminPath
variable {x y : View} {n m i head : Nat} {Q R : View → Prop} {pc src : Addr} {op : Form}

theorem bind (p : AdminPath n x Q) (f : ∀ v, Q v → AdminPath m v R) :
    AdminPath (n+m) x R := by
  induction p with
  | done q => rw [Nat.zero_add]; exact f _ q
  | issue s ip g keep _ ih =>
    rw [Nat.succ_add]
    exact .issue s ip g keep fun t => ih t f

theorem weaken (p : AdminPath n x Q) (f : ∀ v, Q v → R v) : AdminPath n x R :=
  p.bind (m := 0) fun v q => .done (f v q)

theorem atPc (eq : x.pc = pc) (p : AdminPath n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    AdminPath n x Q := by
  rw [← eq] at p
  exact p

theorem noStore (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (clean : ∀ s, (op.eval x s).write = .none)
    (cont : ∀ s, AdminPath n ((op.eval x s).apply x) Q) : AdminPath (n+1) x Q := by
  refine .issue (.inl ⟨site,?_⟩) ip g ?_ cont
  · intro s
    rw [clean]
    intro _ _ hit
    cases hit
  · intro s r
    rw [clean]
    exact Frame.refl _

theorem branch {cc : BitVec 4} {d : BitVec 8}
    (site : Site pc (Form.jcc cc d)) (dst fall : Addr)
    (hd : pc+2+d.signExtend 64 = dst) (hf : pc+2 = fall) (low : dst.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : AdminPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags)
      then dst else fall} Q) : AdminPath (n+1) x Q := by
  refine .noStore site ip ?_ (fun _ => rfl) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change AdminPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]
    exact cont

theorem tail (pc : x.pc = 0x209de6) (idx : x.regs[1] = bump i) (hi : i < 16) :
    AdminPath 3 x (CountedTail 1 (i+1) 16 0x209de0 0x209def x) := by
  apply AdminPath.atPc pc
  refine AdminPath.noStore ip209de6 rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [idx,bump_next]
  refine AdminPath.noStore ip209de9 rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_normalize
  refine AdminPath.branch ip209ded 0x209de0 0x209def (by decide +kernel)
    (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AdminPath.done
  refine ⟨bump_branch (limit := 16) (i+1) hi (by decide) _ _,?_,?_,rfl,rfl⟩
  · intro j hj keep
    have ne : 1 ≠ j := fun eq => keep (by simp [eq])
    simp [ne]
  · simp

theorem write (head : Nat) (hi : i < 16) (r : Ram) (v : BitVec 32) :
    Frame RxRegion r (memStore r (dword (Tx.adminSqEntryAddr head) i) v) := by
  have bound : 0x1601000 ≤ (dword (Tx.adminSqEntryAddr head) i).toNat ∧
      (dword (Tx.adminSqEntryAddr head) i).toNat + 4 ≤ 0x1601800 := by
    change 0x1601000 ≤ (BitVec.ofNat 64 (0x1601000 + 64*(head%32)) + BitVec.ofNat 64 (4*i)).toNat ∧
      (BitVec.ofNat 64 (0x1601000 + 64*(head%32)) + BitVec.ofNat 64 (4*i)).toNat + 4 ≤ 0x1601800
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega
  exact Frame.afterWrite r _ v (Frame.refl _) (by omega)
    fun p hp lo top => by unfold RxRegion at hp; omega

theorem step (ax : x.regs[0] = Tx.adminSqEntryAddr head) (di : x.regs[7] = src)
    (safe : Inside Workspace src 64) (hi : i < 16) (h : AdminLoop x src head i y) :
    AdminPath 5 y (AdminLoop x src head (i+1)) := by
  have pc : y.pc = 0x209de0 := h.pc.trans (by simp [Nat.ne_of_lt hi])
  have dst := (h.regs 0 (by decide) (by decide)).trans ax
  have arg := (h.regs 7 (by decide) (by decide)).trans di
  have read : Inside Workspace (dword src i) 4 := safe.sub _ _ (by omega)
  have store : Inside Dma (dword (Tx.adminSqEntryAddr head) i) 4 :=
    (adminInside head).sub _ _ (by omega)
  have val : memLoad y.ram (dword src i) 32 = command x.ram src i :=
    (h.mem.source (adminInside head)).load read
  apply AdminPath.atPc pc
  refine AdminPath.noStore ip209de0 rfl ?_ (fun _ => rfl) fun _ => ?_
  · simp [Form.load32,View.ea,View.reg,Disp.value,arg,h.index,scaled4]
    exact read.mono fun _ hp => .inl hp
  direct_normalize
  refine AdminPath.issue (.inr dma209de3) rfl ?_ ?_ fun _ => ?_
  · simp [dma32,View.ea,View.reg,Disp.value,dst,h.index,scaled4]
    exact store
  · intro _ r
    simp [dma32,Form.store32,Write.ram,View.ea,View.reg,Disp.value,dst,h.index,scaled4]
    exact write head hi r _
  simp only [dma32]
  direct_normalize
  unfold dword at val
  simp only [dst,arg,h.index,scaled4,val]
  refine AdminPath.weaken (tail rfl (by simp [h.index]) hi) ?_
  intro z t
  obtain ⟨f,hf⟩ := h.flags
  refine ⟨t.pc,t.index,?_,?_,?_⟩
  · intro j hj free
    have n2 : 2 ≠ j := fun e => free (by simp [e])
    rw [t.keep j hj (by simp at free; simp [free.1])]
    simp [n2]
    exact h.regs j hj free
  · rw [t.flags]
    change ∃ f, (cmpSpec (bump (i+1)) (bump 16)).store y.flags = StatusFlags.store f x.flags
    rw [hf,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [t.ram]
    exact h.mem.store hi (adminInside head)

theorem copy (pc : x.pc = 0x209de0) (ax : x.regs[0] = Tx.adminSqEntryAddr head)
    (cx : x.regs[1] = 1) (di : x.regs[7] = src) (safe : Inside Workspace src 64) :
    AdminPath (5*15) x (AdminLoop x src head 16) := by
  have loop (left j : Nat) (count : j + left = 16) (v : View) (h : AdminLoop x src head j v) :
      AdminPath (5*left) v (AdminLoop x src head 16) := by
    induction left generalizing j v with
    | zero =>
      have eq : j = 16 := by omega
      exact .done (eq ▸ h)
    | succ l ih =>
      rw [Nat.mul_succ,Nat.add_comm]
      exact (step ax di safe (by omega) h).bind fun z post => ih _ (by omega) z post
  exact loop 15 1 rfl x ⟨pc,cx,KeepsRegs.refl _ _,
      ⟨StatusFlags.ofRFLAGS x.flags,(StatusFlags.store_ofRFLAGS _).symm⟩,.start⟩

end AdminPath
end Kernel.Proofs.Direct.RunService
