import Kernel.Proofs.FamilyWait4Paths
import Kernel.Proofs.FamilyWait4Outcome

namespace Kernel.Proofs.Direct.FamilyWait4
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y : View} {s : Addr}

theorem pushRam_saved (stack : Stack s) (x : View) :
    memLoad (pushRam s x) s 64 = memLoad x.ram s 64 ∧
    memLoad (pushRam s x) (s - 8) 64 = x.regs[5] ∧
    memLoad (pushRam s x) (s - 16) 64 = x.regs[15] ∧
    memLoad (pushRam s x) (s - 24) 64 = x.regs[14] ∧
    memLoad (pushRam s x) (s - 32) 64 = x.regs[13] ∧
    memLoad (pushRam s x) (s - 40) 64 = x.regs[12] ∧
    memLoad (pushRam s x) (s - 48) 64 = x.regs[3] ∧
    memLoad (pushRam s x) (s - 64) 64 = x.regs[1] := by
  rcases stack with rfl | rfl | rfl <;>
  · unfold pushRam
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (disch := decide +kernel) only [read_back,read_past]

def noneResult (found : Bool) (opts : Addr) : Addr :=
  if found then ((~~~opts.setWidth 32 &&& 1).setWidth 64) <<< 62 else 0xfffffffffffffff6

structure Returned (s : Addr) (x : View) (r : Addr) (m : Ram) (z : View) : Prop where
  pc : z.pc = memLoad x.ram s 64
  sp : z.regs[4] = s + 8
  ax : z.regs[0] = r
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  ram : z.ram = m

theorem bodyNone (stack : Stack s) (ip : x.pc = 0x201c50) (sp : x.regs[4] = s)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4) (low : (memLoad x.ram s 64).toNat < 2^30)
    (none : firstZombie (pushRam s x) x.regs[7] x.regs[6] 16 0 = none) :
    Cert (17 + (loopCost (pushRam s x) x.regs[7] x.regs[6] 16 0 +
      ((if (false || anySelected (pushRam s x) x.regs[7] x.regs[6] 16 0) then 9 else 5) + 9))) x
      (Returned s x (noneResult (false || anySelected (pushRam s x) x.regs[7] x.regs[6] 16 0)
        x.regs[1]) (pushRam s x)) := by
  refine (prologue stack ip sp).bind fun y1 st => ?_
  have hd : Head y1.regs (pushRam s x) 0 false y1 :=
    ⟨st.head.pc,st.head.bx,st.head.r13,st.head.r14,st.head.r9,st.head.keep,st.ram⟩
  refine (scan hd st.r12 st.si caller).bind fun w sw => ?_
  have en := scan_ended 16 0 false none sw
  have bp : w.regs[5] = s - 8 := (en.keep 5 (by decide) (by decide)).trans st.bp
  refine (noZombie stack en.pc bp en.r14 en.r9).bind fun v nv => ?_
  obtain ⟨vpc,v7,v4,v5,vram⟩ := nv
  have vsp : v.regs[4] = s - 88 := v4.trans ((en.keep 4 (by decide) (by decide)).trans st.sp)
  have saved := pushRam_saved stack x
  have vr : v.ram = pushRam s x := vram.trans en.ram
  refine (epilogue stack vpc vsp (by rw [vr]; exact saved.1) low).weaken ?_
  rintro z ⟨zpc,z4,z0,z5,z15,z14,z13,z12,z3,zram⟩
  rw [vr] at z5 z15 z14 z13 z12 z3
  refine ⟨zpc,z4,?_,z3.trans saved.2.2.2.2.2.2.1,
    z5.trans saved.2.1,z12.trans saved.2.2.2.2.2.1,z13.trans saved.2.2.2.2.1,
    z14.trans saved.2.2.2.1,z15.trans saved.2.2.1,zram.trans vr⟩
  rw [z0,v7,noneResult,en.ram,saved.2.2.2.2.2.2.2]

def Saved (s : Addr) (x : View) (m : Ram) : Prop :=
  memLoad m s 64 = memLoad x.ram s 64 ∧ memLoad m (s - 8) 64 = x.regs[5] ∧
  memLoad m (s - 16) 64 = x.regs[15] ∧ memLoad m (s - 24) 64 = x.regs[14] ∧
  memLoad m (s - 32) 64 = x.regs[13] ∧ memLoad m (s - 40) 64 = x.regs[12] ∧
  memLoad m (s - 48) 64 = x.regs[3]

theorem saved_push (stack : Stack s) (x : View) : Saved s x (pushRam s x) :=
  let h := pushRam_saved stack x
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

variable {k : Nat} {m : Ram}

theorem slot_off_toNat (hk : k < 16) (off : Nat) (h : off ≤ 912) :
    (slot k + BitVec.ofNat 64 off).toNat = 0x20d4c0 + 912 * k + off := by
  rw [BitVec.toNat_add,slot_toNat hk,BitVec.toNat_ofNat]
  omega

theorem freeLoad (hk : k < 16) (m : Ram) (a : Addr) (lo : 0x1220000 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x1240000) : memLoad (freeRam m k) a 64 = memLoad m a 64 := by
  have e := slot_toNat hk
  have e8 : (slot k + 8).toNat = 0x20d4c0 + 912 * k + 8 := slot_off_toNat hk 8 (by omega)
  unfold freeRam
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
  all_goals
    unfold Separate
    first
      | (rw [e8]; omega)
      | (rw [e]; omega)

theorem saved_free (stack : Stack s) (hk : k < 16) (h : Saved s x m) : Saved s x (freeRam m k) := by
  rcases stack with rfl | rfl | rfl <;>
  · obtain ⟨a,b,c,d,e,f,g⟩ := h
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [freeLoad hk _ _ (by decide) (by decide)] <;> assumption

theorem toReturn {r : Addr} (stack : Stack s) (pc : y.pc = 0x201d45) (sp : y.regs[4] = s - 88)
    (sv : Saved s x y.ram) (low : (memLoad x.ram s 64).toNat < 2^30) (di : y.regs[7] = r) :
    Cert 9 y (Returned s x r y.ram) := by
  refine (epilogue stack pc sp sv.1 low).weaken ?_
  rintro z ⟨zpc,z4,z0,z5,z15,z14,z13,z12,z3,zram⟩
  exact ⟨zpc,z4,z0.trans di,z3.trans sv.2.2.2.2.2.2,z5.trans sv.2.1,z12.trans sv.2.2.2.2.2.1,
    z13.trans sv.2.2.2.2.1,z14.trans sv.2.2.2.1,z15.trans sv.2.2.1,zram⟩

structure AtZombie (s : Addr) (k : Nat) (x : View) (m : Ram) (w : View) : Prop where
  pc : w.pc = 0x201ca9
  bx : w.regs[3] = slot k
  sp : w.regs[4] = s - 88
  bp : w.regs[5] = s - 8
  r14 : w.regs[14] = 0
  r15 : w.regs[15] = x.regs[2]
  r12 : w.regs[12] = x.regs[7]
  ram : w.ram = m

theorem bodyZombie (stack : Stack s) (ip : x.pc = 0x201c50) (sp : x.regs[4] = s)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (some : firstZombie (pushRam s x) x.regs[7] x.regs[6] 16 0 = .some k) :
    Cert (17 + loopCost (pushRam s x) x.regs[7] x.regs[6] 16 0) x
      (AtZombie s k x (pushRam s x)) := by
  refine (prologue stack ip sp).bind fun y1 st => ?_
  have hd : Head y1.regs (pushRam s x) 0 false y1 :=
    ⟨st.head.pc,st.head.bx,st.head.r13,st.head.r14,st.head.r9,st.head.keep,st.ram⟩
  refine (scan hd st.r12 st.si caller).weaken fun w sw => ?_
  have z := scan_zombie 16 0 false k some sw
  exact ⟨z.pc,z.bx,(z.keep 4 (by decide) (by decide)).trans st.sp,
    (z.keep 5 (by decide) (by decide)).trans st.bp,z.r14,
    (z.keep 15 (by decide) (by decide)).trans st.r15,(z.keep 12 (by decide) (by decide)).trans st.r12,
    z.ram⟩

structure AtFree (s : Addr) (k : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201ced
  bx : z.regs[3] = slot k
  sp : z.regs[4] = s - 88
  bp : z.regs[5] = s - 8
  r14 : z.regs[14] = 0
  di : z.regs[7] = (pidAt m k).setWidth 64
  ram : z.ram = m

theorem quietFree (hk : k < 16) (h : AtZombie s k x m y) (r15 : x.regs[2] = 0) :
    Cert 3 y (AtFree s k m) := by
  refine (zombieQuiet h.pc (h.r15.trans r15)).bind (m := 1) fun v ⟨vpc,vregs,vram⟩ => ?_
  refine (pidLoad hk vpc (by rw [vregs]; exact h.bx)).weaken ?_
  rintro z ⟨zpc,z7,zk,zram⟩
  have keep (j : Nat) (hj : j < 32) (ne : j ∉ [7]) : z.regs[j] = y.regs[j] := by
    rw [zk j hj ne,vregs]
  rw [vram,h.ram] at z7
  exact ⟨zpc,(keep 3 (by decide) (by decide)).trans h.bx,(keep 4 (by decide) (by decide)).trans h.sp,
    (keep 5 (by decide) (by decide)).trans h.bp,(keep 14 (by decide) (by decide)).trans h.r14,z7,
    zram.trans (vram.trans h.ram)⟩

theorem afterFree {r : Addr} (stack : Stack s) (hk : k < 16) (pc : y.pc = 0x201cfb)
    (sp : y.regs[4] = s - 88) (r14 : y.regs[14] = 0) (di : y.regs[7] = r)
    (ram : y.ram = freeRam m k) (sv : Saved s x m) (low : (memLoad x.ram s 64).toNat < 2^30) :
    Cert 15 y (Returned s x r (freeRam m k)) := by
  refine (zombieEnd pc r14).bind (m := 9) fun v ⟨vpc,v7,v4,v5,vram⟩ => ?_
  have vr : v.ram = freeRam m k := vram.trans ram
  have sv' : Saved s x v.ram := by rw [vr]; exact saved_free stack hk sv
  exact (toReturn stack vpc (v4.trans sp) sv' low (v7.trans di)).weaken fun z h => by
    rw [vr] at h
    exact h

theorem afterOk (stack : Stack s) (hk : k < 16) (pc : y.pc = 0x201ccc) (sp : y.regs[4] = s - 88)
    (bp : y.regs[5] = s - 8) (bx : y.regs[3] = slot k) (r14 : y.regs[14] = 0)
    (ax : y.regs[0] = 0) : Cert 8 y (AtFree s k y.ram) := by
  refine (afterCopy stack pc sp bp).bind (m := 1) fun v ⟨vpc,_,_,vk,vram⟩ => ?_
  rw [ite_eq_left ax] at vpc
  have keepv (j : Nat) (hj : j < 32) (ne : j ∉ [0,6,7,9]) : v.regs[j] = y.regs[j] := vk j hj ne
  refine (pidLoad hk vpc ((keepv 3 (by decide) (by decide)).trans bx)).weaken ?_
  rintro z ⟨zpc,z7,zk,zram⟩
  have keep (j : Nat) (hj : j < 32) (ne : j ∉ [0,6,7,9]) : z.regs[j] = y.regs[j] := by
    rw [zk j hj (by simp at ne ⊢; omega),keepv j hj ne]
  rw [vram] at z7
  exact ⟨zpc,(keep 3 (by decide) (by decide)).trans bx,(keep 4 (by decide) (by decide)).trans sp,
    (keep 5 (by decide) (by decide)).trans bp,(keep 14 (by decide) (by decide)).trans r14,z7,
    zram.trans vram⟩

theorem afterFail (stack : Stack s) (pc : y.pc = 0x201ccc) (sp : y.regs[4] = s - 88)
    (bp : y.regs[5] = s - 8) (r14 : y.regs[14] = 0) (ax : y.regs[0] ≠ 0)
    (sv : Saved s x y.ram) (low : (memLoad x.ram s 64).toNat < 2^30) :
    Cert 22 y (Returned s x 0xfffffffffffffff2 y.ram) := by
  refine (afterCopy stack pc sp bp).bind (m := 15) fun v ⟨vpc,v7,_,vk,vram⟩ => ?_
  rw [ite_eq_right ax] at vpc v7
  have keepv (j : Nat) (hj : j < 32) (ne : j ∉ [0,6,7,9]) : v.regs[j] = y.regs[j] := vk j hj ne
  refine (zombieEnd vpc ((keepv 14 (by decide) (by decide)).trans r14)).bind (m := 9)
    fun u ⟨upc,u7,u4,u5,uram⟩ => ?_
  have ur : u.ram = y.ram := uram.trans vram
  have sv' : Saved s x u.ram := by rw [ur]; exact sv
  exact (toReturn stack upc (u4.trans ((keepv 4 (by decide) (by decide)).trans sp)) sv' low
    (u7.trans v7)).weaken fun z h => by
    rw [ur] at h
    exact h

end Kernel.Proofs.Direct.FamilyWait4
