import Harness.Proofs.RamfsCalls

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

theorem openEnabled (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x203c70 sp ret)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k) (map : Direct.Mapped r k root)
    (P : Word → Prop) :
    ∃ l v, Path r k l root sp P v ∧ v.pc = 0x203c8e ∧ v.g 4 = down sp 72 ∧
      v.g 5 = down sp 8 ∧ frameOpen r k sp ret v.ram ∧
      sameArea (r.state k).cpu.external v.ram 0x20d000 0x629980 ∧
      v.g 7 = reg (stage r k) 7 ∧ v.g 6 = reg (stage r k) 6 ∧
      v.g 2 = reg (stage r k) 2 ∧ v.g 1 = reg (stage r k) 1 := by
  have s := beginSegment (arena sp P) entry.reach map
  have s := s.next o i203c70 rfl (by
    change Readable _ (reg (stage r k) 7 + 0x2c4) 4
    rw [di]; exact s.proc room slot 708 (by decide))
  have s := s.next o i203c77 rfl rfl
  have pc := enablePC (m := (r.state k).cpu.external) (fsFlag r k) 0x203d4d 0x203c7d yes
  have s := s.castReg 4 (down sp 0) (entry.ptr.trans (down_zero sp).symm)
  have saved : Spills (r.state k).cpu.external sp [ret] := by
    rw [Spills]; exact ⟨by change memLoad _ (down sp 0) 64 = _; rw [down_zero]; exact entry.val,trivial⟩
  have same := sameArea.refl (r.state k).cpu.external 0x20d000 0x629980
  have here := s.room room
  have s := s.next o i203c7d pc ((s.room room).push 0 (by decide) rfl)
  have s := s.castReg 4 (down sp 8) (down_sub sp 0 8)
  have s := s.castRam (memStore _ (down sp 8) (reg (stage r k) 5)) (by
    change memStore _ (down sp 0 - 8) (reg (stage r k) 5) = _
    rw [show down sp 0 - 8 = down sp 8 from down_sub sp 0 8])
  have bd0 := room.cell 8 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 5) bd0.hi (.inr (Nat.le_trans (by decide) bd0.lo)))
  have saved := saved.push here (reg (stage r k) 5) (by simp)
  have s := s.next o i203c7e rfl trivial
  have here := s.room room
  have s := s.next o i203c81 rfl ((s.room room).push 8 (by decide) rfl)
  have s := s.castReg 4 (down sp 16) (down_sub sp 8 8)
  have s := s.castRam (memStore _ (down sp 16) (reg (stage r k) 15)) (by
    change memStore _ (down sp 8 - 8) (reg (stage r k) 15) = _
    rw [show down sp 8 - 8 = down sp 16 from down_sub sp 8 8])
  have bd8 := room.cell 16 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 15) bd8.hi (.inr (Nat.le_trans (by decide) bd8.lo)))
  have saved := saved.push here (reg (stage r k) 15) (by simp)
  have here := s.room room
  have s := s.next o i203c83 rfl ((s.room room).push 16 (by decide) rfl)
  have s := s.castReg 4 (down sp 24) (down_sub sp 16 8)
  have s := s.castRam (memStore _ (down sp 24) (reg (stage r k) 14)) (by
    change memStore _ (down sp 16 - 8) (reg (stage r k) 14) = _
    rw [show down sp 16 - 8 = down sp 24 from down_sub sp 16 8])
  have bd16 := room.cell 24 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 14) bd16.hi (.inr (Nat.le_trans (by decide) bd16.lo)))
  have saved := saved.push here (reg (stage r k) 14) (by simp)
  have here := s.room room
  have s := s.next o i203c85 rfl ((s.room room).push 24 (by decide) rfl)
  have s := s.castReg 4 (down sp 32) (down_sub sp 24 8)
  have s := s.castRam (memStore _ (down sp 32) (reg (stage r k) 13)) (by
    change memStore _ (down sp 24 - 8) (reg (stage r k) 13) = _
    rw [show down sp 24 - 8 = down sp 32 from down_sub sp 24 8])
  have bd24 := room.cell 32 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 13) bd24.hi (.inr (Nat.le_trans (by decide) bd24.lo)))
  have saved := saved.push here (reg (stage r k) 13) (by simp)
  have here := s.room room
  have s := s.next o i203c87 rfl ((s.room room).push 32 (by decide) rfl)
  have s := s.castReg 4 (down sp 40) (down_sub sp 32 8)
  have s := s.castRam (memStore _ (down sp 40) (reg (stage r k) 12)) (by
    change memStore _ (down sp 32 - 8) (reg (stage r k) 12) = _
    rw [show down sp 32 - 8 = down sp 40 from down_sub sp 32 8])
  have bd32 := room.cell 40 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 12) bd32.hi (.inr (Nat.le_trans (by decide) bd32.lo)))
  have saved := saved.push here (reg (stage r k) 12) (by simp)
  have here := s.room room
  have s := s.next o i203c89 rfl ((s.room room).push 40 (by decide) rfl)
  have s := s.castReg 4 (down sp 48) (down_sub sp 40 8)
  have s := s.castRam (memStore _ (down sp 48) (reg (stage r k) 3)) (by
    change memStore _ (down sp 40 - 8) (reg (stage r k) 3) = _
    rw [show down sp 40 - 8 = down sp 48 from down_sub sp 40 8])
  have bd40 := room.cell 48 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 3) bd40.hi (.inr (Nat.le_trans (by decide) bd40.lo)))
  have saved := saved.push here (reg (stage r k) 3) (by simp)
  have s := s.next o i203c8a rfl trivial
  have s := s.castReg 4 (down sp 72) (down_sub sp 48 24)
  exact ⟨_,_,s,rfl,rfl,rfl,saved,same,rfl,rfl,rfl,rfl⟩

theorem openResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x203c70 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k)
    (cb : ResolveABI r root) (P : Word → Prop) :
    ∃ u, Path r k u root sp P (Code.initial r u 0x203caf) ∧
      reg (stage r u) 4 = down sp 72 ∧ frameOpen r k sp ret (r.state u).cpu.external ∧
      sameArea (r.state k).cpu.external (r.state u).cpu.external 0x20d000 0x629300 ∧
      RawResult (r.state u).cpu.external sp 56 52 0x629400 (reg (stage r u) 0) ∧
      reg (stage r u) 3 = reg (stage r k) 2 ∧
      reg (stage r u) 14 = Roles.procAddr slot ∧
      reg (stage r u) 15 = reg (stage r k) 1 ∧
      reg (stage r u) 5 = down sp 8 := by
  obtain ⟨_,v,s,pc,ptr,bp,saved,same,arg,_,dx,cx⟩ :=
    openEnabled o room entry slot di yes map P
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 7 (Roles.procAddr slot) (arg.trans di)
  have s := s.next o i203c8e pc trivial
  have s := s.next o i203c91 rfl trivial
  have s := s.next o i203c94 rfl trivial
  have s := s.next o i203c97 rfl trivial
  have s := s.next o i203c9b rfl trivial
  have s := s.next o i203c9f rfl trivial
  have s := s.next o i203ca4 rfl trivial
  have here := s.room room
  have s := s.pushSlot room i203caa o rfl 0x203caf 0x203f10 72 (by decide) rfl id rfl
  have same := same.trans (stackSame (b := 0x203caf#64) room 80 (by decide) (by decide))
  unfold frameOpen at saved
  have saved := saved.localStore here (d := 80) (b := 0x203caf#64) (by decide) (by simp)
  have atCall := s.caller room 0x203f10 0x203caf 80 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,w,sp',keep,frame',same',res,_⟩ := resolveCall cb room s slot 80 56 52
    0x629300 0x629400 0x203caf (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) atCall saved rfl rfl
    (localDisp sp 48) (localDisp sp 44) rfl
  exact ⟨u,w,sp'.trans (down_add sp 72 8),frame',
    (restrictArea same 0x20d000 0x629300 (by decide) (by decide)).trans same',res,
    (keep 3 (by decide)).trans dx,
    (keep 14 (by decide)).trans rfl,
    (keep 15 (by decide)).trans cx,
    (keep 5 (by decide)).trans rfl⟩
theorem rmdirEnabled (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x2047c0 sp ret)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k) (map : Direct.Mapped r k root)
    (P : Word → Prop) :
    ∃ l v, Path r k l root sp P v ∧ v.pc = 0x2047cf ∧ v.g 4 = down sp 24 ∧
      v.g 5 = down sp 8 ∧ frameRmdir r k sp ret v.ram ∧
      sameArea (r.state k).cpu.external v.ram 0x20d000 0x629980 ∧
      v.g 7 = reg (stage r k) 7 ∧ v.g 6 = reg (stage r k) 6 ∧
      v.g 2 = reg (stage r k) 2 ∧ v.g 1 = reg (stage r k) 1 ∧ v.g 12 = reg (stage r k) 12 ∧ v.g 13 = reg (stage r k) 13 ∧ v.g 14 = reg (stage r k) 14 ∧ v.g 15 = reg (stage r k) 15 := by
  have s := beginSegment (arena sp P) entry.reach map
  have s := s.next o i2047c0 rfl (by
    change Readable _ (reg (stage r k) 7 + 0x2c4) 4
    rw [di]; exact s.proc room slot 708 (by decide))
  have s := s.next o i2047c7 rfl rfl
  have pc := enablePC (m := (r.state k).cpu.external) (fsFlag r k) 0x2047f6 0x2047c9 yes
  have s := s.castReg 4 (down sp 0) (entry.ptr.trans (down_zero sp).symm)
  have saved : Spills (r.state k).cpu.external sp [ret] := by
    rw [Spills]; exact ⟨by change memLoad _ (down sp 0) 64 = _; rw [down_zero]; exact entry.val,trivial⟩
  have same := sameArea.refl (r.state k).cpu.external 0x20d000 0x629980
  have here := s.room room
  have s := s.next o i2047c9 pc ((s.room room).push 0 (by decide) rfl)
  have s := s.castReg 4 (down sp 8) (down_sub sp 0 8)
  have s := s.castRam (memStore _ (down sp 8) (reg (stage r k) 5)) (by
    change memStore _ (down sp 0 - 8) (reg (stage r k) 5) = _
    rw [show down sp 0 - 8 = down sp 8 from down_sub sp 0 8])
  have bd0 := room.cell 8 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 5) bd0.hi (.inr (Nat.le_trans (by decide) bd0.lo)))
  have saved := saved.push here (reg (stage r k) 5) (by simp)
  have s := s.next o i2047ca rfl trivial
  have here := s.room room
  have s := s.next o i2047cd rfl ((s.room room).push 8 (by decide) rfl)
  have s := s.castReg 4 (down sp 16) (down_sub sp 8 8)
  have s := s.castRam (memStore _ (down sp 16) (reg (stage r k) 3)) (by
    change memStore _ (down sp 8 - 8) (reg (stage r k) 3) = _
    rw [show down sp 8 - 8 = down sp 16 from down_sub sp 8 8])
  have bd8 := room.cell 16 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 3) bd8.hi (.inr (Nat.le_trans (by decide) bd8.lo)))
  have saved := saved.push here (reg (stage r k) 3) (by simp)
  have here := s.room room
  have s := s.next o i2047ce rfl ((s.room room).push 16 (by decide) rfl)
  have s := s.castReg 4 (down sp 24) (down_sub sp 16 8)
  have s := s.castRam (memStore _ (down sp 24) (reg (stage r k) 0)) (by
    change memStore _ (down sp 16 - 8) (reg (stage r k) 0) = _
    rw [show down sp 16 - 8 = down sp 24 from down_sub sp 16 8])
  have bd16 := room.cell 24 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 0) bd16.hi (.inr (Nat.le_trans (by decide) bd16.lo)))
  have saved := saved.localStore here (d := 24) (b := reg (stage r k) 0) (by simp) (by simp)
  exact ⟨_,_,s,rfl,rfl,rfl,saved,same,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rmdirResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x2047c0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k)
    (cb : ResolveABI r root) (P : Word → Prop) :
    ∃ u, Path r k u root sp P (Code.initial r u 0x2047ea) ∧
      reg (stage r u) 4 = down sp 24 ∧ frameRmdir r k sp ret (r.state u).cpu.external ∧
      sameArea (r.state k).cpu.external (r.state u).cpu.external 0x20d000 0x629300 ∧
      RawResult (r.state u).cpu.external sp 24 20 0x629400 (reg (stage r u) 0) ∧
      reg (stage r u) 12 = reg (stage r k) 12 ∧
      reg (stage r u) 13 = reg (stage r k) 13 ∧
      reg (stage r u) 14 = reg (stage r k) 14 ∧
      reg (stage r u) 15 = reg (stage r k) 15 ∧
      reg (stage r u) 3 = Roles.procAddr slot ∧
      reg (stage r u) 5 = down sp 8 := by
  obtain ⟨_,v,s,pc,ptr,bp,saved,same,arg,_,dx,cx,e12,e13,e14,e15⟩ :=
    rmdirEnabled o room entry slot di yes map P
  have s := s.castReg 4 (down sp 24) ptr
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 7 (Roles.procAddr slot) (arg.trans di)
  have s := s.next o i2047cf pc trivial
  have s := s.next o i2047d3 rfl trivial
  have s := s.next o i2047d7 rfl trivial
  have s := s.next o i2047dc rfl trivial
  have s := s.next o i2047e2 rfl trivial
  have here := s.room room
  have s := s.pushSlot room i2047e5 o rfl 0x2047ea 0x203f10 24 (by decide) rfl id rfl
  have same := same.trans (stackSame (b := 0x2047ea#64) room 32 (by decide) (by decide))
  unfold frameRmdir at saved
  have saved := saved.localStore here (d := 32) (b := 0x2047ea#64) (by decide) (by simp)
  have atCall := s.caller room 0x203f10 0x2047ea 32 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,w,sp',keep,frame',same',res,_⟩ := resolveCall cb room s slot 32 24 20
    0x629300 0x629400 0x2047ea (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) atCall saved rfl rfl
    (localDisp sp 16) (localDisp sp 12) rfl
  exact ⟨u,w,sp'.trans (down_add sp 24 8),frame',
    (restrictArea same 0x20d000 0x629300 (by decide) (by decide)).trans same',res,
    (keep 12 (by decide)).trans e12,
    (keep 13 (by decide)).trans e13,
    (keep 14 (by decide)).trans e14,
    (keep 15 (by decide)).trans e15,
    (keep 3 (by decide)).trans rfl,
    (keep 5 (by decide)).trans rfl⟩
theorem unlinkEnabled (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204960 sp ret)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k) (map : Direct.Mapped r k root)
    (P : Word → Prop) :
    ∃ l v, Path r k l root sp P v ∧ v.pc = 0x20496f ∧ v.g 4 = down sp 24 ∧
      v.g 5 = down sp 8 ∧ frameUnlink r k sp ret v.ram ∧
      sameArea (r.state k).cpu.external v.ram 0x20d000 0x629980 ∧
      v.g 7 = reg (stage r k) 7 ∧ v.g 6 = reg (stage r k) 6 ∧
      v.g 2 = reg (stage r k) 2 ∧ v.g 1 = reg (stage r k) 1 ∧ v.g 12 = reg (stage r k) 12 ∧ v.g 13 = reg (stage r k) 13 ∧ v.g 14 = reg (stage r k) 14 ∧ v.g 15 = reg (stage r k) 15 := by
  have s := beginSegment (arena sp P) entry.reach map
  have s := s.next o i204960 rfl (by
    change Readable _ (reg (stage r k) 7 + 0x2c4) 4
    rw [di]; exact s.proc room slot 708 (by decide))
  have s := s.next o i204967 rfl rfl
  have pc := enablePC (m := (r.state k).cpu.external) (fsFlag r k) 0x204996 0x204969 yes
  have s := s.castReg 4 (down sp 0) (entry.ptr.trans (down_zero sp).symm)
  have saved : Spills (r.state k).cpu.external sp [ret] := by
    rw [Spills]; exact ⟨by change memLoad _ (down sp 0) 64 = _; rw [down_zero]; exact entry.val,trivial⟩
  have same := sameArea.refl (r.state k).cpu.external 0x20d000 0x629980
  have here := s.room room
  have s := s.next o i204969 pc ((s.room room).push 0 (by decide) rfl)
  have s := s.castReg 4 (down sp 8) (down_sub sp 0 8)
  have s := s.castRam (memStore _ (down sp 8) (reg (stage r k) 5)) (by
    change memStore _ (down sp 0 - 8) (reg (stage r k) 5) = _
    rw [show down sp 0 - 8 = down sp 8 from down_sub sp 0 8])
  have bd0 := room.cell 8 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 5) bd0.hi (.inr (Nat.le_trans (by decide) bd0.lo)))
  have saved := saved.push here (reg (stage r k) 5) (by simp)
  have s := s.next o i20496a rfl trivial
  have here := s.room room
  have s := s.next o i20496d rfl ((s.room room).push 8 (by decide) rfl)
  have s := s.castReg 4 (down sp 16) (down_sub sp 8 8)
  have s := s.castRam (memStore _ (down sp 16) (reg (stage r k) 3)) (by
    change memStore _ (down sp 8 - 8) (reg (stage r k) 3) = _
    rw [show down sp 8 - 8 = down sp 16 from down_sub sp 8 8])
  have bd8 := room.cell 16 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 3) bd8.hi (.inr (Nat.le_trans (by decide) bd8.lo)))
  have saved := saved.push here (reg (stage r k) 3) (by simp)
  have here := s.room room
  have s := s.next o i20496e rfl ((s.room room).push 16 (by decide) rfl)
  have s := s.castReg 4 (down sp 24) (down_sub sp 16 8)
  have s := s.castRam (memStore _ (down sp 24) (reg (stage r k) 0)) (by
    change memStore _ (down sp 16 - 8) (reg (stage r k) 0) = _
    rw [show down sp 16 - 8 = down sp 24 from down_sub sp 16 8])
  have bd16 := room.cell 24 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 0) bd16.hi (.inr (Nat.le_trans (by decide) bd16.lo)))
  have saved := saved.localStore here (d := 24) (b := reg (stage r k) 0) (by simp) (by simp)
  exact ⟨_,_,s,rfl,rfl,rfl,saved,same,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unlinkResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204960 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k)
    (cb : ResolveABI r root) (P : Word → Prop) :
    ∃ u, Path r k u root sp P (Code.initial r u 0x20498a) ∧
      reg (stage r u) 4 = down sp 24 ∧ frameUnlink r k sp ret (r.state u).cpu.external ∧
      sameArea (r.state k).cpu.external (r.state u).cpu.external 0x20d000 0x629300 ∧
      RawResult (r.state u).cpu.external sp 24 20 0x629400 (reg (stage r u) 0) ∧
      reg (stage r u) 12 = reg (stage r k) 12 ∧
      reg (stage r u) 13 = reg (stage r k) 13 ∧
      reg (stage r u) 14 = reg (stage r k) 14 ∧
      reg (stage r u) 15 = reg (stage r k) 15 ∧
      reg (stage r u) 3 = Roles.procAddr slot ∧
      reg (stage r u) 5 = down sp 8 := by
  obtain ⟨_,v,s,pc,ptr,bp,saved,same,arg,_,dx,cx,e12,e13,e14,e15⟩ :=
    unlinkEnabled o room entry slot di yes map P
  have s := s.castReg 4 (down sp 24) ptr
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 7 (Roles.procAddr slot) (arg.trans di)
  have s := s.next o i20496f pc trivial
  have s := s.next o i204973 rfl trivial
  have s := s.next o i204977 rfl trivial
  have s := s.next o i20497c rfl trivial
  have s := s.next o i204982 rfl trivial
  have here := s.room room
  have s := s.pushSlot room i204985 o rfl 0x20498a 0x203f10 24 (by decide) rfl id rfl
  have same := same.trans (stackSame (b := 0x20498a#64) room 32 (by decide) (by decide))
  unfold frameUnlink at saved
  have saved := saved.localStore here (d := 32) (b := 0x20498a#64) (by decide) (by simp)
  have atCall := s.caller room 0x203f10 0x20498a 32 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,w,sp',keep,frame',same',res,_⟩ := resolveCall cb room s slot 32 24 20
    0x629300 0x629400 0x20498a (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) atCall saved rfl rfl
    (localDisp sp 16) (localDisp sp 12) rfl
  exact ⟨u,w,sp'.trans (down_add sp 24 8),frame',
    (restrictArea same 0x20d000 0x629300 (by decide) (by decide)).trans same',res,
    (keep 12 (by decide)).trans e12,
    (keep 13 (by decide)).trans e13,
    (keep 14 (by decide)).trans e14,
    (keep 15 (by decide)).trans e15,
    (keep 3 (by decide)).trans rfl,
    (keep 5 (by decide)).trans rfl⟩
theorem renameEnabled (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204ab0 sp ret)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k) (map : Direct.Mapped r k root)
    (P : Word → Prop) :
    ∃ l v, Path r k l root sp P v ∧ v.pc = 0x204ac8 ∧ v.g 4 = down sp 56 ∧
      v.g 5 = down sp 8 ∧ frameRename r k sp ret v.ram ∧
      sameArea (r.state k).cpu.external v.ram 0x20d000 0x629980 ∧
      v.g 7 = reg (stage r k) 7 ∧ v.g 6 = reg (stage r k) 6 ∧
      v.g 2 = reg (stage r k) 2 ∧ v.g 1 = reg (stage r k) 1 ∧ v.g 13 = reg (stage r k) 13 := by
  have s := beginSegment (arena sp P) entry.reach map
  have s := s.next o i204ab0 rfl (by
    change Readable _ (reg (stage r k) 7 + 0x2c4) 4
    rw [di]; exact s.proc room slot 708 (by decide))
  have s := s.next o i204ab7 rfl rfl
  have pc := enablePC (m := (r.state k).cpu.external) (fsFlag r k) 0x204b1b 0x204ab9 yes
  have s := s.castReg 4 (down sp 0) (entry.ptr.trans (down_zero sp).symm)
  have saved : Spills (r.state k).cpu.external sp [ret] := by
    rw [Spills]; exact ⟨by change memLoad _ (down sp 0) 64 = _; rw [down_zero]; exact entry.val,trivial⟩
  have same := sameArea.refl (r.state k).cpu.external 0x20d000 0x629980
  have here := s.room room
  have s := s.next o i204ab9 pc ((s.room room).push 0 (by decide) rfl)
  have s := s.castReg 4 (down sp 8) (down_sub sp 0 8)
  have s := s.castRam (memStore _ (down sp 8) (reg (stage r k) 5)) (by
    change memStore _ (down sp 0 - 8) (reg (stage r k) 5) = _
    rw [show down sp 0 - 8 = down sp 8 from down_sub sp 0 8])
  have bd0 := room.cell 8 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 5) bd0.hi (.inr (Nat.le_trans (by decide) bd0.lo)))
  have saved := saved.push here (reg (stage r k) 5) (by simp)
  have s := s.next o i204aba rfl trivial
  have here := s.room room
  have s := s.next o i204abd rfl ((s.room room).push 8 (by decide) rfl)
  have s := s.castReg 4 (down sp 16) (down_sub sp 8 8)
  have s := s.castRam (memStore _ (down sp 16) (reg (stage r k) 15)) (by
    change memStore _ (down sp 8 - 8) (reg (stage r k) 15) = _
    rw [show down sp 8 - 8 = down sp 16 from down_sub sp 8 8])
  have bd8 := room.cell 16 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 15) bd8.hi (.inr (Nat.le_trans (by decide) bd8.lo)))
  have saved := saved.push here (reg (stage r k) 15) (by simp)
  have here := s.room room
  have s := s.next o i204abf rfl ((s.room room).push 16 (by decide) rfl)
  have s := s.castReg 4 (down sp 24) (down_sub sp 16 8)
  have s := s.castRam (memStore _ (down sp 24) (reg (stage r k) 14)) (by
    change memStore _ (down sp 16 - 8) (reg (stage r k) 14) = _
    rw [show down sp 16 - 8 = down sp 24 from down_sub sp 16 8])
  have bd16 := room.cell 24 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 14) bd16.hi (.inr (Nat.le_trans (by decide) bd16.lo)))
  have saved := saved.push here (reg (stage r k) 14) (by simp)
  have here := s.room room
  have s := s.next o i204ac1 rfl ((s.room room).push 24 (by decide) rfl)
  have s := s.castReg 4 (down sp 32) (down_sub sp 24 8)
  have s := s.castRam (memStore _ (down sp 32) (reg (stage r k) 12)) (by
    change memStore _ (down sp 24 - 8) (reg (stage r k) 12) = _
    rw [show down sp 24 - 8 = down sp 32 from down_sub sp 24 8])
  have bd24 := room.cell 32 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 12) bd24.hi (.inr (Nat.le_trans (by decide) bd24.lo)))
  have saved := saved.push here (reg (stage r k) 12) (by simp)
  have here := s.room room
  have s := s.next o i204ac3 rfl ((s.room room).push 32 (by decide) rfl)
  have s := s.castReg 4 (down sp 40) (down_sub sp 32 8)
  have s := s.castRam (memStore _ (down sp 40) (reg (stage r k) 3)) (by
    change memStore _ (down sp 32 - 8) (reg (stage r k) 3) = _
    rw [show down sp 32 - 8 = down sp 40 from down_sub sp 32 8])
  have bd32 := room.cell 40 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 3) bd32.hi (.inr (Nat.le_trans (by decide) bd32.lo)))
  have saved := saved.push here (reg (stage r k) 3) (by simp)
  have s := s.next o i204ac4 rfl trivial
  have s := s.castReg 4 (down sp 56) (down_sub sp 40 16)
  exact ⟨_,_,s,rfl,rfl,rfl,saved,same,rfl,rfl,rfl,rfl,rfl⟩

theorem renameResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204ab0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k)
    (cb : ResolveABI r root) (P : Word → Prop) :
    ∃ u, Path r k u root sp P (Code.initial r u 0x204ae6) ∧
      reg (stage r u) 4 = down sp 56 ∧ frameRename r k sp ret (r.state u).cpu.external ∧
      sameArea (r.state k).cpu.external (r.state u).cpu.external 0x20d000 0x629300 ∧
      RawResult (r.state u).cpu.external sp 56 52 0x629400 (reg (stage r u) 0) ∧
      reg (stage r u) 13 = reg (stage r k) 13 ∧
      reg (stage r u) 3 = Roles.procAddr slot ∧
      reg (stage r u) 14 = reg (stage r k) 2 ∧
      reg (stage r u) 5 = down sp 8 := by
  obtain ⟨_,v,s,pc,ptr,bp,saved,same,arg,_,dx,cx,e13⟩ :=
    renameEnabled o room entry slot di yes map P
  have s := s.castReg 4 (down sp 56) ptr
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 7 (Roles.procAddr slot) (arg.trans di)
  have s := s.next o i204ac8 pc trivial
  have s := s.next o i204acb rfl trivial
  have s := s.next o i204ace rfl trivial
  have s := s.next o i204ad2 rfl trivial
  have s := s.next o i204ad6 rfl trivial
  have s := s.next o i204adb rfl trivial
  have here := s.room room
  have s := s.pushSlot room i204ae1 o rfl 0x204ae6 0x203f10 56 (by decide) rfl id rfl
  have same := same.trans (stackSame (b := 0x204ae6#64) room 64 (by decide) (by decide))
  unfold frameRename at saved
  have saved := saved.localStore here (d := 64) (b := 0x204ae6#64) (by decide) (by simp)
  have atCall := s.caller room 0x203f10 0x204ae6 64 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,w,sp',keep,frame',same',res,_⟩ := resolveCall cb room s slot 64 56 52
    0x629300 0x629400 0x204ae6 (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) atCall saved rfl rfl
    (localDisp sp 48) (localDisp sp 44) rfl
  exact ⟨u,w,sp'.trans (down_add sp 56 8),frame',
    (restrictArea same 0x20d000 0x629300 (by decide) (by decide)).trans same',res,
    (keep 13 (by decide)).trans e13,
    (keep 3 (by decide)).trans rfl,
    (keep 14 (by decide)).trans dx,
    (keep 5 (by decide)).trans rfl⟩
theorem chdirEnabled (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204d20 sp ret)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k) (map : Direct.Mapped r k root)
    (P : Word → Prop) :
    ∃ l v, Path r k l root sp P v ∧ v.pc = 0x204d2f ∧ v.g 4 = down sp 24 ∧
      v.g 5 = down sp 8 ∧ frameChdir r k sp ret v.ram ∧
      sameArea (r.state k).cpu.external v.ram 0x20d000 0x629980 ∧
      v.g 7 = reg (stage r k) 7 ∧ v.g 6 = reg (stage r k) 6 ∧
      v.g 2 = reg (stage r k) 2 ∧ v.g 1 = reg (stage r k) 1 ∧ v.g 12 = reg (stage r k) 12 ∧ v.g 13 = reg (stage r k) 13 ∧ v.g 14 = reg (stage r k) 14 ∧ v.g 15 = reg (stage r k) 15 := by
  have s := beginSegment (arena sp P) entry.reach map
  have s := s.next o i204d20 rfl (by
    change Readable _ (reg (stage r k) 7 + 0x2c4) 4
    rw [di]; exact s.proc room slot 708 (by decide))
  have s := s.next o i204d27 rfl rfl
  have pc := enablePC (m := (r.state k).cpu.external) (fsFlag r k) 0x204d56 0x204d29 yes
  have s := s.castReg 4 (down sp 0) (entry.ptr.trans (down_zero sp).symm)
  have saved : Spills (r.state k).cpu.external sp [ret] := by
    rw [Spills]; exact ⟨by change memLoad _ (down sp 0) 64 = _; rw [down_zero]; exact entry.val,trivial⟩
  have same := sameArea.refl (r.state k).cpu.external 0x20d000 0x629980
  have here := s.room room
  have s := s.next o i204d29 pc ((s.room room).push 0 (by decide) rfl)
  have s := s.castReg 4 (down sp 8) (down_sub sp 0 8)
  have s := s.castRam (memStore _ (down sp 8) (reg (stage r k) 5)) (by
    change memStore _ (down sp 0 - 8) (reg (stage r k) 5) = _
    rw [show down sp 0 - 8 = down sp 8 from down_sub sp 0 8])
  have bd0 := room.cell 8 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 5) bd0.hi (.inr (Nat.le_trans (by decide) bd0.lo)))
  have saved := saved.push here (reg (stage r k) 5) (by simp)
  have s := s.next o i204d2a rfl trivial
  have here := s.room room
  have s := s.next o i204d2d rfl ((s.room room).push 8 (by decide) rfl)
  have s := s.castReg 4 (down sp 16) (down_sub sp 8 8)
  have s := s.castRam (memStore _ (down sp 16) (reg (stage r k) 3)) (by
    change memStore _ (down sp 8 - 8) (reg (stage r k) 3) = _
    rw [show down sp 8 - 8 = down sp 16 from down_sub sp 8 8])
  have bd8 := room.cell 16 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 3) bd8.hi (.inr (Nat.le_trans (by decide) bd8.lo)))
  have saved := saved.push here (reg (stage r k) 3) (by simp)
  have here := s.room room
  have s := s.next o i204d2e rfl ((s.room room).push 16 (by decide) rfl)
  have s := s.castReg 4 (down sp 24) (down_sub sp 16 8)
  have s := s.castRam (memStore _ (down sp 24) (reg (stage r k) 0)) (by
    change memStore _ (down sp 16 - 8) (reg (stage r k) 0) = _
    rw [show down sp 16 - 8 = down sp 24 from down_sub sp 16 8])
  have bd16 := room.cell 24 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 0) bd16.hi (.inr (Nat.le_trans (by decide) bd16.lo)))
  have saved := saved.localStore here (d := 24) (b := reg (stage r k) 0) (by simp) (by simp)
  exact ⟨_,_,s,rfl,rfl,rfl,saved,same,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem chdirResolve (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204d20 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot) (yes : ¬ Deny r k)
    (cb : ResolveABI r root) (P : Word → Prop) :
    ∃ u, Path r k u root sp P (Code.initial r u 0x204d4a) ∧
      reg (stage r u) 4 = down sp 24 ∧ frameChdir r k sp ret (r.state u).cpu.external ∧
      sameArea (r.state k).cpu.external (r.state u).cpu.external 0x20d000 0x629300 ∧
      RawResult (r.state u).cpu.external sp 24 20 0x629400 (reg (stage r u) 0) ∧
      reg (stage r u) 12 = reg (stage r k) 12 ∧
      reg (stage r u) 13 = reg (stage r k) 13 ∧
      reg (stage r u) 14 = reg (stage r k) 14 ∧
      reg (stage r u) 15 = reg (stage r k) 15 ∧
      reg (stage r u) 3 = Roles.procAddr slot ∧
      reg (stage r u) 5 = down sp 8 := by
  obtain ⟨_,v,s,pc,ptr,bp,saved,same,arg,_,dx,cx,e12,e13,e14,e15⟩ :=
    chdirEnabled o room entry slot di yes map P
  have s := s.castReg 4 (down sp 24) ptr
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 7 (Roles.procAddr slot) (arg.trans di)
  have s := s.next o i204d2f pc trivial
  have s := s.next o i204d32 rfl trivial
  have s := s.next o i204d36 rfl trivial
  have s := s.next o i204d3a rfl trivial
  have s := s.next o i204d3f rfl trivial
  have here := s.room room
  have s := s.pushSlot room i204d45 o rfl 0x204d4a 0x203f10 24 (by decide) rfl id rfl
  have same := same.trans (stackSame (b := 0x204d4a#64) room 32 (by decide) (by decide))
  unfold frameChdir at saved
  have saved := saved.localStore here (d := 32) (b := 0x204d4a#64) (by decide) (by simp)
  have atCall := s.caller room 0x203f10 0x204d4a 32 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,w,sp',keep,frame',same',res,_⟩ := resolveCall cb room s slot 32 24 20
    0x629300 0x629400 0x204d4a (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) atCall saved rfl rfl
    (localDisp sp 16) (localDisp sp 12) rfl
  exact ⟨u,w,sp'.trans (down_add sp 24 8),frame',
    (restrictArea same 0x20d000 0x629300 (by decide) (by decide)).trans same',res,
    (keep 12 (by decide)).trans e12,
    (keep 13 (by decide)).trans e13,
    (keep 14 (by decide)).trans e14,
    (keep 15 (by decide)).trans e15,
    (keep 3 (by decide)).trans rfl,
    (keep 5 (by decide)).trans rfl⟩

end RamfsMut
end JobChannel.HTTPS.Agent.Low
