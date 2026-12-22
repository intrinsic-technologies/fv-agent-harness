import Kernel.Proofs.ProcessFilesRenameKind

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoParent)
open Kernel.Proofs.Registry.PC
open Paths.Remove (Kind)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {o c k d : Nat}

inductive AvoidsSource (n : Ram) (o : Nat) : Nat → Prop where
  | root : AvoidsSource n o 0
  | step {c : Nat} : c ≠ 0 → c ≠ o → AvoidsSource n o (inoParent n c).toNat →
      AvoidsSource n o c

def CheckedEdit (n : Ram) (o t d : Nat) (last : Ram) : Prop :=
  (Kind.wrong .rmdir n o = true ∨ AvoidsSource n o d) ∧ Edited n o t d last

def Exit (n : Ram) (o c : Nat) (tgt : Addr) : Prop :=
  tgt = 0x204bfb ∨ (tgt = 0x204c2e ∧ AvoidsSource n o c)

theorem stopped (hk : k ≤ 255) (hc : c < 256) (stop : BitVec.ofNat 32 c = 0 ∨ 254 < k) :
    ∃ cost tgt, Exit n o c tgt ∧ ∀ base x, Walk base o n k c x →
      PhysicalJournal.Cert cost x (WalkDone base n tgt) := by
  by_cases z : BitVec.ofNat 32 c = 0
  · have eq : c = 0 := by
      have h := congrArg BitVec.toNat z
      rw [BitVec.toNat_ofNat] at h
      change c % 2^32 = 0 at h
      omega
    refine ⟨2,0x204c2e,.inr ⟨rfl,by rw [eq]; exact .root⟩,fun base x h => (walkZero h).weaken ?_⟩
    rintro y ⟨pc,regs,ram⟩
    exact ⟨by rw [pc,ite_eq_left z],by rw [regs]; exact h.keep,ram.trans h.ram⟩
  have top : 254 < k := stop.resolve_left z
  refine ⟨2+2,0x204bfb,.inl rfl,fun base x h => (walkZero h).bind (m := 2) ?_⟩
  rintro y ⟨pc,regs,ram⟩
  have yax : y.regs[0].setWidth 32 = BitVec.ofNat 32 k := by rw [regs]; exact h.ax
  refine (walkBound (pc.trans (ite_eq_right z))).weaken ?_
  rintro u ⟨upc,uregs,uram⟩
  refine ⟨?_,by rw [uregs,regs]; exact h.keep,uram.trans (ram.trans h.ram)⟩
  rw [upc,yax,aboveFE k hk]
  simp [top]

theorem walkSafe (parents : ∀ p, p < 256 → (inoParent n p).toNat < 256) :
    ∀ fuel k c, k + fuel = 255 → c < 256 → c ≠ o →
      ∃ cost tgt, Exit n o c tgt ∧ ∀ base x, Walk base o n k c x →
        PhysicalJournal.Cert cost x (WalkDone base n tgt) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k c hk hc _
    exact stopped (by omega) hc (.inr (by omega))
  | succ fuel ih =>
    intro k c hk hc diff
    by_cases stop : BitVec.ofNat 32 c = 0 ∨ 254 < k
    · exact stopped (by omega) hc stop
    have z : BitVec.ofNat 32 c ≠ 0 := fun e => stop (.inl e)
    have hk' : k ≤ 254 := by omega
    by_cases found : inoParent n c = BitVec.ofNat 32 o
    · refine ⟨2+(2+6)+1,0x204bfb,.inl rfl,fun base x h => (walkIter hk' hc z h).bind (m := 1) ?_⟩
      rintro v ⟨vpc,_,_,_,vkeep,vram⟩
      refine (walkFound (by rw [vpc,ite_eq_left found])).weaken ?_
      rintro u ⟨upc,uregs,uram⟩
      exact ⟨upc,by rw [uregs]; exact vkeep,uram.trans vram⟩
    have next : (inoParent n c).toNat ≠ o := by
      intro eq
      exact found (by rw [← eq,ofNatToNat])
    obtain ⟨r,tgt,htgt,rest⟩ := ih (k+1) (inoParent n c).toNat (by omega) (parents c hc) next
    have up : Exit n o c tgt := by
      rcases htgt with h | ⟨h,safe⟩
      · exact .inl h
      exact .inr ⟨h,.step (by intro eq; exact z (by rw [eq]; rfl)) diff safe⟩
    refine ⟨2+(2+6)+r,tgt,up,fun base x h => (walkIter hk' hc z h).bind (m := r) ?_⟩
    rintro v ⟨vpc,vax,vsi,vcx,vkeep,vram⟩
    exact rest base v ⟨by rw [vpc,ite_eq_right found],vax,by rw [vsi,ofNatToNat],vcx,vkeep,vram⟩

theorem ancStage (n : Ram) (O T : BitVec 32) (ho : O.toNat < 256) (lo' : 4 ≤ O.toNat)
    (hd : d < 256) (hT : T.toNat < 256 ∨ T = 0xffffffff)
    (tlo : T ≠ 0xffffffff → T.toNat ≠ 0 → 4 ≤ T.toNat) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204bdb → x.regs[1] = O.setWidth 64 →
      x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 → x.regs[3] = T.setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (CheckedEdit n O.toNat T.toNat d)) := by
  obtain ⟨kc,kind⟩ := kindStage (rs := rs) (m := m) n T hT tlo lo' ho hd rt
  have idxOf (x : View) (r1 : x.regs[1] = O.setWidth 64) :
      x.regs[1] = (BitVec.ofNat 32 O.toNat).setWidth 64 := by rw [r1,ofNatToNat]
  by_cases odir : Kind.wrong .rmdir n O.toNat = true
  · refine ⟨5+kc,fun x h ram pc r1 r14 r3 => (oldKind pc ho (idxOf x r1)).bind ?_⟩
    rintro y ⟨ypc,r15,dx,keep,yram⟩
    have same (r : Nat) (hr : r < 32) (n0 : r ∉ [2,15]) : y.regs[r] = x.regs[r] := keep r hr n0
    refine (kind y (h.keep (same 4 (by decide) (by decide)) (same 5 (by decide) (by decide)) yram)
      (yram.trans ram) (by rw [ypc,ram,ite_eq_left odir]) (by rw [same 3 (by decide) (by decide)]; exact r3)
      (by rw [dx,ram]) r15 (by rw [same 14 (by decide) (by decide)]; exact r14)).weaken ?_
    exact fun _ out => out.map fun _ edit => ⟨.inl odir,edit⟩
  have stepIn : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204bdb → x.regs[1] = O.setWidth 64 →
      PhysicalJournal.Cert (5+2) x (fun y => y.pc = (if x.regs[14].setWidth 32 = O
        then 0x204bfb else 0x204c07) ∧ y.regs[15] = BitVec.ofNat 64 (8296*O.toNat) ∧
        y.regs[2].setWidth 32 = 0xf000 &&& inoMode n O.toNat ∧
        KeepsRegs [2,15] x.regs y.regs ∧ y.ram = n) := by
    intro x h ram pc r1
    refine (oldKind pc ho (idxOf x r1)).bind ?_
    rintro y ⟨ypc,r15,dx,keep,yram⟩
    refine (selfTest (by rw [ypc,ram,ite_eq_right odir])).weaken ?_
    rintro z ⟨zpc,zregs,zram⟩
    refine ⟨?_,by rw [zregs]; exact r15,by rw [zregs,dx,ram],by rw [zregs]; exact keep,
      by rw [zram,yram,ram]⟩
    rw [zpc,keep 14 (by decide) (by decide),keep 1 (by decide) (by decide),r1,narrow]
  by_cases self : BitVec.ofNat 32 d = O
  · refine ⟨(5+2)+(2+7),fun x h ram pc r1 r14 r3 => (stepIn x h ram pc r1).bind ?_⟩
    rintro y ⟨ypc,_,_,keep,yram⟩
    have live := h.keep (y := y) (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide))
      (yram.trans ram.symm)
    exact invalid live (by rw [ypc,r14,narrow,ite_eq_left self]) yram
  obtain ⟨wc,tgt,htgt,run⟩ := walkSafe (o := O.toNat) (n := n) rt.boot.fs.parent 255 0 d rfl hd
    (fun e => self (by rw [e,ofNatToNat]))
  have walkIn : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204bdb → x.regs[1] = O.setWidth 64 →
      x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert ((5+2)+(2+wc)) x (fun u => u.pc = tgt ∧
        u.regs[15] = BitVec.ofNat 64 (8296*O.toNat) ∧
        u.regs[2].setWidth 32 = 0xf000 &&& inoMode n O.toNat ∧
        KeepsRegs [0,2,6,15] x.regs u.regs ∧ u.ram = n) := by
    intro x h ram pc r1 r14
    refine (stepIn x h ram pc r1).bind ?_
    rintro y ⟨ypc,yr15,ydx,keep,yram⟩
    have y14 : y.regs[14] = (BitVec.ofNat 32 d).setWidth 64 := by
      rw [keep 14 (by decide) (by decide)]; exact r14
    have y1 : y.regs[1] = (BitVec.ofNat 32 O.toNat).setWidth 64 := by
      rw [keep 1 (by decide) (by decide)]; exact idxOf x r1
    refine (walkStart (by rw [ypc,r14,narrow,ite_eq_right self]) y1 y14).bind ?_
    intro v hv
    rw [yram] at hv
    refine (run y.regs v hv).weaken ?_
    rintro u ⟨upc,ukeep,uram⟩
    refine ⟨upc,by rw [ukeep 15 (by decide) (by decide)]; exact yr15,
      by rw [ukeep 2 (by decide) (by decide)]; exact ydx,?_,uram⟩
    exact (keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
      (ukeep.mono (by intro t ht; simp at ht ⊢; omega))
  rcases htgt with rfl | ⟨rfl,safe⟩
  · refine ⟨((5+2)+(2+wc))+(2+7),fun x h ram pc r1 r14 r3 => (walkIn x h ram pc r1 r14).bind ?_⟩
    rintro u ⟨upc,_,_,keep,uram⟩
    exact invalid (h.keep (y := u) (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide))
      (uram.trans ram.symm)) upc uram
  refine ⟨((5+2)+(2+wc))+kc,fun x h ram pc r1 r14 r3 => (walkIn x h ram pc r1 r14).bind ?_⟩
  rintro u ⟨upc,u15,udx,keep,uram⟩
  refine (kind u (h.keep (y := u) (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide))
      (uram.trans ram.symm)) uram upc (by rw [keep 3 (by decide) (by decide)]; exact r3) udx u15
    (by rw [keep 14 (by decide) (by decide)]; exact r14)).weaken ?_
  exact fun _ out => out.map fun _ edit => ⟨.inr safe,edit⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
