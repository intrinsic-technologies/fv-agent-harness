import Kernel.Proofs.FamilyVectorsPollSites
import Kernel.Proofs.FsRecoveryPutPipe
import Kernel.Proofs.ColdGuardSlotFcntlLookup
import Kernel.Proofs.BorrowFormsPollDeadline

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe (lookup_guard)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t : Addr} {k : Nat} {x y z w : View}

theorem shift8 (k : Nat) : bump k <<< 3 = bump (8*k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 k * BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]; rfl

theorem entry_ea (t : Addr) (k off : Nat) (d : Addr) (hd : t - 8#64 + d = t - 344#64 + bump off) :
    t - 8#64 + (bump k <<< 3) + d = t - 344#64 + bump (8*k + off) := by
  rw [shift8,BitVec.add_assoc,BitVec.add_comm (bump _),← BitVec.add_assoc,hd,BitVec.add_assoc]
  congr 1
  unfold bump
  rw [← BitVec.ofNat_add,Nat.add_comm]

theorem fd_ea (t : Addr) (k : Nat) :
    t - 8#64 + (bump k <<< 3) + 0xfffffffffffffeb0#64 = t - 344#64 + bump (8*k + 0) :=
  entry_ea t k 0 _ (by unfold bump; bv_omega)

theorem ev_ea (t : Addr) (k : Nat) :
    t - 8#64 + (bump k <<< 3) + 0xfffffffffffffeb4#64 = t - 344#64 + bump (8*k + 4) :=
  entry_ea t k 4 _ (by unfold bump; bv_omega)

theorem rev_ea (t : Addr) (k : Nat) :
    t - 8#64 + (bump k <<< 3) + 0xfffffffffffffeb6#64 = t - 344#64 + bump (8*k + 6) :=
  entry_ea t k 6 _ (by unfold bump; bv_omega)

theorem sign_bit (a : BitVec 32) (af : Bool) : condHolds 8#4 (testSpec af a a) = a.msb :=
  sign_test a af

theorem zext (v : BitVec 32) : v.setWidth 64 = bump v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [bump]

theorem shift4 (f : Nat) : bump f <<< 2 = bump (4*f) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 f * BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]; rfl

theorem slot_ea (i : Fin 16) (f : Nat) :
    Schedule.procAddr i + (bump f <<< 2) + 0x308#64 = fieldAddr i (0x308 + 4*f) := by
  rw [shift4]
  change BitVec.ofNat 64 (0x20d210 + 912 * i.val) + BitVec.ofNat 64 (4*f) + BitVec.ofNat 64 0x308 =
    BitVec.ofNat 64 (0x20d210 + 912 * i.val) + BitVec.ofNat 64 (0x308 + 4*f)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm (4*f) 776]

def fdWord (t : Addr) (k : Nat) (m : Ram) : BitVec 32 := memLoad m (t - 344#64 + bump (8*k + 0)) 32

theorem Stack.entry (st : Stack t) (hk : k < 32) (off n : Nat) (fit : off + n ≤ 8) :
    Inside Workspace (t - 344#64 + bump (8*k + off)) n :=
  st.array.sub (8*k + off) n (by omega)

structure Head (t : Addr) (k : Nat) (y : View) : Prop where
  pc : y.pc = 0x20877c
  bp : y.regs[5] = t - 8
  idx : y.regs[12] = bump k

structure Fetched (t : Addr) (k : Nat) (y z : View) : Prop where
  pc : z.pc = if (fdWord t k y.ram).msb then 0x208760 else 0x20878d
  ax : z.regs[0] = (fdWord t k y.ram).setWidth 64
  keep : KeepsRegs [0,1] y.regs z.regs
  ram : z.ram = y.ram

theorem Head.fetch (h : Head t k y) (st : Stack t) (hk : k < 32) : Cert 4 y (Fetched t k y) := by
  have a := fd_ea t k
  apply Cert.atPc h.pc
  slot_step ip20877c with [Direct.RandomRun.load32X,h.bp,h.idx,a]
  · exact (st.entry hk 0 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip208784 with []
  slot_step ip208789 with [Direct.PrepMap.test32]
  refine Cert.jcc ip20878b 0x208760 0x20878d (by decide) rfl (by decide) rfl (.done ⟨?_,?_,?_,rfl⟩)
  · simp [StatusFlags.ofRFLAGS_store,sign_bit,fdWord] <;> rfl
  · simp [fdWord]
  · intro j hj k
    simp at k
    simp [Ne.symm k.1,Ne.symm k.2]

structure Classed (t : Addr) (k : Nat) (x y z : View) : Prop where
  pc : z.pc = if fdWord t k x.ram = 0x400 then 0x20879d else 0x2087e0
  ax : z.regs[0] = (fdWord t k x.ram).setWidth 64
  keep : KeepsRegs [3] y.regs z.regs
  ram : z.ram = x.ram

theorem Fetched.classify (f : Fetched t k x y) (h : Head t k x) (st : Stack t) (hk : k < 32)
    (pos : (fdWord t k x.ram).msb = false) : Cert 3 y (Classed t k x y) := by
  have pc : y.pc = 0x20878d := by rw [f.pc,pos]; rfl
  have bp : y.regs[5] = t - 8 := (f.keep 5 (by decide) (by decide)).trans h.bp
  have idx : y.regs[12] = bump k := (f.keep 12 (by decide) (by decide)).trans h.idx
  have a := ev_ea t k
  apply Cert.atPc pc
  slot_step ip20878d with [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,
    bp,idx,a]
  · exact (st.entry hk 4 2 (by decide)).mono fun _ => Workspace.input
  slot_step ip208796 with [Direct.PrepPci.cmpEax,f.ax]
  refine Cert.jcc ip20879b 0x2087e0 0x20879d (by decide) rfl (by decide) rfl (.done ⟨?_,?_,?_,?_⟩)
  · simp only [StatusFlags.ofRFLAGS_store,condHolds_5,cmpSpec_ZF]
    by_cases e : fdWord t k x.ram = 0x400 <;> simp [e]
  · simp [f.ax]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]
  · rw [f.ram]

structure Same (dest : Addr) (y z : View) : Prop where
  pc : z.pc = dest
  regs : z.regs = y.regs
  ram : z.ram = y.ram

theorem Classed.bound (c : Classed t k x w y) (other : fdWord t k x.ram ≠ 0x400) :
    Cert 2 y (Same (if 31 < (fdWord t k x.ram).toNat then 0x2087fa else 0x2087e5) y) := by
  have pc : y.pc = 0x2087e0 := by rw [c.pc,ite_eq_right other]
  apply Cert.atPc pc
  slot_step ip2087e0 with []
  refine Cert.jcc ip2087e3 0x2087fa 0x2087e5 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_ja,decide_eq_true_eq,c.ax]
  simp

theorem zero_test (af : Bool) : condHolds 4#4 (testSpec af 0#8 0#8) = true := by
  cases af <;> rfl

theorem slot_valid (n : BitVec 16) :
    (!(cmpSpec (BitVec.setWidth 16 (BitVec.setWidth 64 n + 18446744073709551487#64)) 65408#16).CF) =
      decide (FsRun.Fcntl.Valid n) := by
  have e : BitVec.setWidth 16 (BitVec.setWidth 64 n + 18446744073709551487#64) =
      ((n.setWidth 64 - 129).setWidth 32).setWidth 16 := by
    first | bv_omega | bv_kernel
  rw [e]
  change (!(cmpSpec (((n.setWidth 64 - 129).setWidth 32).setWidth 16) 65408).CF) = _
  unfold FsRun.Fcntl.Valid
  by_cases ok : 0 < n.toNat ∧ n.toNat ≤ 128
  · have cf : (cmpSpec (((n.setWidth 64 - 129).setWidth 32).setWidth 16) 65408).CF = false :=
      Bool.eq_false_iff.mpr fun h => (lookup_guard n).mp h ok
    rw [cf,decide_eq_true ok]
    rfl
  · rw [(lookup_guard n).mpr ok,decide_eq_false ok]
    rfl

theorem pollnval (pc : y.pc = 0x2087fa) :
    Cert 5 y (fun z => z.pc = 0x208760 ∧ KeepsRegs [1,2] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip2087fa with []
  slot_step ip2087fc with []
  slot_step ip20880e with []
  slot_step ip208813 with [Direct.PrepCert.Form.testBytes]
  refine Cert.jcc32 ip208815 0x208760 0x20881b (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,rfl⟩)
  · simp [StatusFlags.ofRFLAGS_store,zero_test] <;> rfl
  · intro j hj k
    simp at k
    simp [Ne.symm k.1,Ne.symm k.2]

def slotOf (i : Fin 16) (t : Addr) (k : Nat) (m : Ram) : BitVec 16 :=
  memLoad m (fieldAddr i (0x308 + 4*(fdWord t k m).toNat)) 16

theorem slot (pc : y.pc = 0x2087e5) (ax : y.regs[0] = (fdWord t k x.ram).setWidth 64)
    (ram : y.ram = x.ram)
    (proc : y.regs[14] = Schedule.procAddr i) (small : (fdWord t k x.ram).toNat ≤ 31) :
    Cert 4 y (fun z => z.pc = (if FsRun.Fcntl.Valid (slotOf i t k x.ram) then 0x2087fe else 0x2087fa) ∧
      z.regs[0] = (slotOf i t k x.ram).setWidth 64 ∧ KeepsRegs [0,1] y.regs z.regs ∧
      z.ram = y.ram) := by
  have a := slot_ea i (fdWord t k x.ram).toNat
  have hs : memLoad y.ram (fieldAddr i (0x308 + 4*(fdWord t k x.ram).toNat)) 16 =
      slotOf i t k x.ram := by rw [ram]; rfl
  apply Cert.atPc pc
  slot_step ip2087e5 with [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,
    proc,ax,zext,a,hs]
  · exact (proc_inside i (off := 0x308 + 4*(fdWord t k x.ram).toNat) (k := 2) (by omega)).mono
      fun _ => Workspace.input
  slot_step ip2087ee with [Direct.PrepMap.lea32,leaSpec]
  slot_step WordCompare.ip2087f4 with [Direct.WordCompare.regImm8]
  refine Cert.jcc ip2087f8 0x2087fe 0x2087fa (by decide) rfl (by decide) rfl (.done ⟨?_,?_,?_,?_⟩)
  · simp only [StatusFlags.ofRFLAGS_store,condHolds_3]
    rw [slot_valid]
    by_cases v : FsRun.Fcntl.Valid (slotOf i t k x.ram) <;> simp [v] <;> rfl
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]
  · rfl

theorem ofile_value (n : BitVec 16) (pos : 0 < n.toNat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 n - 1#32) <<< 3 +
      BitVec.setWidth 64 (BitVec.setWidth 32 n - 1#32) <<< 4 + 2170208#64 =
      Kernel.Proofs.KernelObjects.FdPipe.ofilePointer n := by
  have hn : n ≠ 0 := by intro h; simp [h] at pos
  dsimp only [Kernel.Proofs.KernelObjects.FdPipe.ofilePointer,Kernel.Proofs.SymbolRegions.ofilesRegion]
  bv_kernel

theorem ofile_field (n : BitVec 16) (live : FsRun.Fcntl.Valid n) (off : Nat) (_ho : off ≤ 8) :
    Kernel.Proofs.KernelObjects.FdPipe.ofilePointer n + BitVec.ofNat 64 off =
      Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (n.toNat - 1) off := by
  obtain ⟨lo,hi⟩ := live
  dsimp only [Kernel.Proofs.KernelObjects.FdPipe.ofilePointer,Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField,
    Kernel.Proofs.SymbolRegions.ofilesRegion]
  first
    | bv_omega
    | (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem cmp_eq {n : Nat} (a b : BitVec n) : condHolds 4#4 (cmpSpec a b) = (a == b) := by
  change condHolds 4 (cmpSpec a b) = _
  rw [condHolds_4,cmpSpec_ZF]

theorem cmp_ne {n : Nat} (a b : BitVec n) : condHolds 5#4 (cmpSpec a b) = !(a == b) := by
  change condHolds 5 (cmpSpec a b) = _
  rw [condHolds_5,cmpSpec_ZF]

theorem ofile (pc : y.pc = 0x2087fe) (n : BitVec 16) (ax : y.regs[0] = n.setWidth 64)
    (live : FsRun.Fcntl.Valid n) :
    Cert 7 y (fun z => z.pc = 0x20881b ∧ z.regs[0] = Kernel.Proofs.KernelObjects.FdPipe.ofilePointer n ∧
      KeepsRegs [0,1,2] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip2087fe with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,ax]
  slot_step ip208800 with [Direct.Form.lea,leaSpec]
  slot_step ip208804 with [Direct.Form.lea,leaSpec]
  slot_step ip20880c with [Direct.PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_step ip20880e with []
  slot_step ip208813 with [Direct.PrepCert.Form.testBytes]
  refine Cert.jcc32 ip208815 0x208760 0x20881b (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.low_byte]
    rfl
  · dsimp only
    rw [Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide),
      Vector.getElem_set_self]
    exact ofile_value n live.1
  · intro j hj k
    simp at k
    simp [Ne.symm k.1,Ne.symm k.2.1,Ne.symm k.2.2]

def kindOf (n : BitVec 16) (m : Ram) : BitVec 32 :=
  memLoad m (Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (n.toNat - 1) 4) 32

theorem kind (pc : y.pc = 0x20881b) (n : BitVec 16)
    (ax : y.regs[0] = Kernel.Proofs.KernelObjects.FdPipe.ofilePointer n) (live : FsRun.Fcntl.Valid n) :
    Cert 3 y (fun z => z.pc = (if kindOf n y.ram = 4 then 0x208730 else 0x208827) ∧
      z.regs[2] = (kindOf n y.ram).setWidth 64 ∧ KeepsRegs [2] y.regs z.regs ∧ z.ram = y.ram) := by
  have a := ofile_field n live 4 (by decide)
  have hb : n.toNat - 1 < 128 := by have := live.2; omega
  apply Cert.atPc pc
  slot_step ip20881b with [Direct.Form.load32,ax,a]
  · exact (FsRecovery.Close.file ⟨_,hb⟩ (off := 4) (by decide)).mono fun _ => Workspace.input
  slot_step ip20881e with []
  refine Cert.jcc32 ip208821 0x208730 0x208827 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · simp [kindOf,StatusFlags.ofRFLAGS_store,cmp_eq] <;> first | rfl | skip
  · simp [kindOf]
  · intro j hj k
    simp at k
    simp [Ne.symm k]

theorem other (pc : y.pc = 0x208827) :
    Cert 3 y (fun z => z.pc = (if y.regs[2].setWidth 32 = 3 then 0x208835 else 0x208759) ∧
      KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip208827 with []
  slot_step ip20882c with []
  refine Cert.jcc32 ip20882f 0x208759 0x208835 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,rfl⟩)
  · by_cases e : y.regs[2].setWidth 32 = 3 <;>
      simp [e,StatusFlags.ofRFLAGS_store,cmp_ne] <;> first | rfl | skip
  · intro j hj k
    simp at k
    simp [Ne.symm k]

def objOf (n : BitVec 16) (m : Ram) : BitVec 32 :=
  memLoad m (Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (n.toNat - 1) 8) 32

def headerWord (n : BitVec 16) (m : Ram) (off : Nat) : BitVec 32 :=
  memLoad m (Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeField (objOf n m).toNat off) 32

theorem count_ea (o : BitVec 32) :
    o.setWidth 64 * 4120#64 + 0x212970#64 = Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeField o.toNat 16 :=
  Kernel.Proofs.KernelObjects.FdPipe.Linked.OfilePut.addr_pipe o 16 (by decide)

theorem writer (pc : y.pc = 0x208730) (n : BitVec 16)
    (ax : y.regs[0] = Kernel.Proofs.KernelObjects.FdPipe.ofilePointer n) (live : FsRun.Fcntl.Valid n)
    (obj : (objOf n y.ram).toNat < 16) :
    Cert 4 y (fun z => z.pc = (if headerWord n y.ram 4 = 0 then 0x20885d else 0x208747) ∧
      z.regs[0] = (objOf n y.ram).setWidth 64 * 4120#64 ∧ KeepsRegs [0] y.regs z.regs ∧
      z.ram = y.ram) := by
  have a := ofile_field n live 8 (by decide)
  have hb : n.toNat - 1 < 128 := by have := live.2; omega
  have r := FsRecovery.Close.readers_ea (objOf n y.ram)
  have ho : memLoad y.ram (Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (n.toNat - 1) 8) 32 =
      objOf n y.ram := rfl
  have hw : memLoad y.ram (Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeField (objOf n y.ram).toNat 4) 32 =
      headerWord n y.ram 4 := rfl
  apply Cert.atPc pc
  slot_step ip208730 with [Direct.Form.load32,ax,a,ho]
  · exact (FsRecovery.Close.file ⟨_,hb⟩ (off := 8) (by decide)).mono fun _ => Workspace.input
  slot_step ip208733 with [Direct.Form.mulImm32,Direct.Form.mul_value]
  slot_step ip20873a with [Direct.ProcessRun.cmpDword,r,hw]
  · exact (FsRecovery.Close.pipe obj (off := 4) (n := 4) (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc32 ip208741 0x20885d 0x208747 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · by_cases e : headerWord n y.ram 4 = 0 <;>
      simp [e,StatusFlags.ofRFLAGS_store,cmp_eq] <;> first | rfl | skip
  · simp
  · intro j hj k
    simp at k
    simp [Ne.symm k]

theorem pollerr (pc : y.pc = 0x20885d) :
    Cert 2 y (fun z => z.pc = 0x208759 ∧ KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip20885d with []
  refine Cert.jump ip208862 0x208759 (by decide) (by decide) rfl (.done ⟨rfl,?_,rfl⟩)
  intro j hj k
  simp at k
  simp [Ne.symm k]

theorem pollout (pc : y.pc = 0x208747) (o : BitVec 32) (obj : o.toNat < 16)
    (ax : y.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 4 y (fun z => z.pc = 0x208759 ∧ KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  have c := count_ea o
  apply Cert.atPc pc
  slot_step ip208747 with []
  slot_step DwordCompare.ip208749 with [Direct.DwordCompare.imm32,Direct.DwordCompare.loadFlags,ax,c]
  · exact (FsRecovery.Close.pipe obj (off := 16) (n := 4) (by decide)).mono fun _ => Workspace.input
  slot_step ip208753 with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_step ip208756 with [Direct.PrepPci.shl32]
  refine .done ⟨rfl,?_,rfl⟩
  intro j hj k
  simp at k
  simp [Ne.symm k]

theorem reader (pc : y.pc = 0x208835) (n : BitVec 16)
    (ax : y.regs[0] = Kernel.Proofs.KernelObjects.FdPipe.ofilePointer n) (live : FsRun.Fcntl.Valid n)
    (obj : (objOf n y.ram).toNat < 16) :
    Cert 9 y (fun z => z.pc = 0x208759 ∧ KeepsRegs [0,1,2] y.regs z.regs ∧ z.ram = y.ram) := by
  have a := ofile_field n live 8 (by decide)
  have hb : n.toNat - 1 < 128 := by have := live.2; omega
  have c := count_ea (objOf n y.ram)
  have r := FsRecovery.Close.writers_ea (objOf n y.ram)
  have ho : memLoad y.ram (Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (n.toNat - 1) 8) 32 =
      objOf n y.ram := rfl
  apply Cert.atPc pc
  slot_step ip208835 with [Direct.Form.load32,ax,a,ho]
  · exact (FsRecovery.Close.file ⟨_,hb⟩ (off := 8) (by decide)).mono fun _ => Workspace.input
  slot_step ip208838 with [Direct.Form.mulImm32,Direct.Form.mul_value]
  slot_step ip20883f with []
  slot_step ip208841 with [Direct.ProcessRun.cmpDword,c]
  · exact (FsRecovery.Close.pipe obj (off := 16) (n := 4) (by decide)).mono fun _ => Workspace.input
  slot_step ip208848 with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_step ip20884b with [Direct.PrepMap.lea32,leaSpec]
  slot_step ip20884e with [Direct.ProcessRun.cmpDword,r]
  · exact (FsRecovery.Close.pipe obj (off := 8) (n := 4) (by decide)).mono fun _ => Workspace.input
  slot_step ip208855 with [Direct.PrepMap.cmov32]
  refine Cert.jump ip208858 0x208759 (by decide) (by decide) rfl (.done ⟨rfl,?_,rfl⟩)
  intro j hj k
  simp at k
  simp [Ne.symm k.1,Ne.symm k.2.1,Ne.symm k.2.2]

theorem merge (pc : y.pc = 0x208759) :
    Cert 3 y (fun z => z.pc = 0x208760 ∧ KeepsRegs [1,3] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip208759 with [Direct.Borrow.or32Imm8]
  slot_step ip20875c with [Direct.IngressFilter.and32]
  slot_step ip20875e with []
  refine .done ⟨rfl,?_,rfl⟩
  intro j hj k
  simp at k
  simp [Ne.symm k.1,Ne.symm k.2]

theorem store (st : Stack t) (hk : k < 32) (pc : y.pc = 0x208760) (bp : y.regs[5] = t - 8)
    (idx : y.regs[12] = bump k) :
    Cert 1 y (fun z => z.pc = 0x208769 ∧ z.regs = y.regs ∧
      ∃ v : BitVec 16, z.ram = memStore y.ram (t - 344#64 + bump (8*k + 6)) v) := by
  have a := rev_ea t k
  apply Cert.atPc pc
  slot_step ip208760 with [FsRun.Fcntl.store16X,bp,idx,a]
  · exact st.entry hk 6 2 (by decide)
  exact .done ⟨rfl,rfl,_,rfl⟩

structure Probed (y z : View) : Prop where
  pc : z.pc = 0x208760
  keep : KeepsRegs [0,1,2,3] y.regs z.regs
  ram : z.ram = y.ram

theorem keeps {c : List Nat} {rs ss : Regs} (a : KeepsRegs c rs ss)
    (h : ∀ j ∈ c, j ∈ [0,1,2,3]) : KeepsRegs [0,1,2,3] rs ss := a.mono h

theorem same_regs {rs ss : Regs} (e : ss = rs) : KeepsRegs [0,1,2,3] rs ss :=
  fun _ _ _ => by rw [e]

def PipeBound (i : Fin 16) (t : Addr) (k : Nat) (m : Ram) : Prop :=
  FsRun.Fcntl.Valid (slotOf i t k m) →
    (kindOf (slotOf i t k m) m = 4 ∨ kindOf (slotOf i t k m) m = 3) →
    (objOf (slotOf i t k m) m).toNat < 16

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
