import Kernel.Proofs.FsSyscallOpenReturn
import Kernel.Proofs.WordCompareOpenCall
import Kernel.Proofs.FsSyscallPutRefs
import Kernel.Proofs.FsSyscallOpenAllocRun

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
registry_journal SlotModel.FsRun.Open.Ofile.search
registry_journal SlotModel.FsRun.Open.Ofile.exhausted
registry_journal SlotModel.FsRun.Open.Ofile.fileKind
registry_journal SlotModel.FsRun.Open.Ofile.test
registry_journal SlotModel.FsRun.Open.Ofile.leave
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
leaf_journal SlotModel.FsRun.Open.Ofile.search
leaf_journal SlotModel.FsRun.Open.Ofile.exhausted
leaf_journal SlotModel.FsRun.Open.Ofile.fileKind
leaf_journal SlotModel.FsRun.Open.Ofile.test
leaf_journal SlotModel.FsRun.Open.Ofile.leave
end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile.Lift
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe ForkTables OpenArgs
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoRefs)
open Direct.FsRecovery.Inode (scale refs_ea saved)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen LeafCert widenStore)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (avoidStack release_area widen_kept)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x y z : View} {i j : Nat} {r : Option Nat}

theorem fileWrite {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960) :
    Avoids (Widen ReleaseAll) (Write.store a v).journal := by
  apply widenStore (FsRecovery.Close.avoid_fileArea lo hi) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem fieldWrite {n : Nat} {v : BitVec n} (hj : j < 128) (off : Nat) (fit : off + n/8 ≤ 24) :
    Avoids (Widen ReleaseAll) (Write.store (ofileAddr j + BitVec.ofNat 64 off) v).journal := by
  have base := ofileAddr_nat j hj
  have ea : (ofileAddr j + BitVec.ofNat 64 off).toNat = 0x211d60 + 24*j + off := by
    rw [BitVec.toNat_add,base,BitVec.toNat_ofNat]
    omega
  exact fileWrite (by omega) (by omega)

theorem widenAvoid {js : List (Addr × UInt8)}
    (h : Avoids (Widen Kernel.Proofs.Registry.PC.Journal.kept) js) : Avoids (Widen ReleaseAll) js :=
  ⟨h.1,fun p b mem hq => h.2 p b mem (widen_kept p hq)⟩

theorem fieldWrite0 {n : Nat} {v : BitVec n} (hj : j < 128) (fit : n/8 ≤ 24) :
    Avoids (Widen ReleaseAll) (Write.store (ofileAddr j) v).journal := by
  have base := ofileAddr_nat j hj
  exact fileWrite (by omega) (by omega)

theorem entry (hi : i < 256) (pc : x.pc = 0x202160) (sp : x.regs[4] = 0x123fec8)
    (kind : x.regs[7] = 1 ∨ x.regs[7] = 2)
    (obj : x.regs[6].setWidth 32 = BitVec.ofNat 32 i) :
    LeafCert ReleaseAll 8 x (Entry x i) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip202160 rfl unchanged rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack release_area _ (by decide) (by decide) _
  jstep (markOther _ _ ip202161 rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip202164 rfl unchanged rfl) with [Direct.PrepMap.lea32,leaSpec]
  all_goals try exact trivial
  jstep (markOther _ _ ip202167 rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip202169 rfl unchanged rfl) with [scale hi obj]
  all_goals try exact trivial
  jstep (markOther _ _ ip202170 rfl unchanged rfl) with [Direct.Form.lea,leaSpec,refs_ea]
  all_goals try exact trivial
  jstep (markOther _ _ ip202177 rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip20217d rfl unchanged rfl) with [Direct.PrepCert.Form.xor32X]
  all_goals try exact trivial
  apply AvoidCert.done
  refine ⟨rfl,?_,by simp,?_,?_,?_,?_,rfl⟩
  · rcases kind with k | k <;> simp [k]
  · simp
  · simp [ofileAddr,Kernel.Proofs.SymbolRegions.ofilesRegion]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem init (hj : j < 128) (pc : x.pc = 0x202188) (ptr : x.regs[9] = ofileAddr j) :
    LeafCert ReleaseAll 5 x (fun y => y.pc = 0x2021a3 ∧ y.regs = x.regs ∧
      y.ram = initOpenFile (args x) x.ram (ofileAddr j)) := by
  have ok := area hj
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip202188 rfl unchanged rfl) with [ptr]
  · simpa using ok.sub 0 4 (by decide)
  · exact fieldWrite0 hj (by decide)
  jstep (markOther _ _ ip20218f rfl unchanged rfl) with [ptr]
  · exact ok.sub 4 4 (by decide)
  · exact fieldWrite hj 4 (by decide)
  jstep (markOther _ _ ip202193 rfl unchanged rfl) with [ptr]
  · exact ok.sub 8 4 (by decide)
  · exact fieldWrite hj 8 (by decide)
  jstep (markOther _ _ ip202197 rfl unchanged rfl) with [ptr]
  · exact ok.sub 12 4 (by decide)
  · exact fieldWrite hj 12 (by decide)
  jstep (markOther _ _ ip20219b rfl unchanged rfl) with [ptr]
  · exact ok.sub 16 8 (by decide)
  · exact fieldWrite hj 16 (by decide)
  exact .done ⟨rfl,rfl,rfl⟩

theorem inc (hi : i < 256) (pc : x.pc = 0x2021ab)
    (refAddr : x.regs[8] = inodeAddr i + 32) :
    LeafCert ReleaseAll 3 x (fun y => y.pc = 0x2021c0 ∧ y.regs = Vector.set x.regs 0 x.regs[10] ∧
      y.ram = addRef x.ram i) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2021ab rfl unchanged rfl) with [incMem32X,refAddr]
  · exact (Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode.inode hi).sub 32 4 (by decide)
  · exact widenAvoid (Paths.inodeWrite (off := 32) hi (by decide))
  jstep (markOther _ _ ip2021ae rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip2021b1 rfl unchanged rfl) with []
  all_goals try exact trivial
  exact .done ⟨rfl,rfl,rfl⟩

theorem install (hi : i < 256) (kind : x.regs[1] = 0 ∨ x.regs[1] = 1)
    (refAddr : x.regs[8] = inodeAddr i + 32) (hit : stop (some j) x) :
    LeafCert ReleaseAll 13 x (fun y => y.pc = 0x2021dc ∧ y.regs = Vector.set x.regs 0 (bump j) ∧
      y.ram = installed (args x) x.ram i j) := by
  obtain ⟨pc,hj,ptr,idx,zero,_⟩ := hit
  refine AvoidCert.bind (n := 5) (k := 8) (init hj pc ptr) ?_
  rintro a ⟨ap,ar,am⟩
  refine AvoidCert.bind (n := 3) (k := 5)
    ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.fileKind ap
      (by rw [ar]; exact kind)).mono widen_kept) ?_
  rintro b ⟨bp,br,bm⟩
  refine AvoidCert.bind (n := 3) (k := 2) (inc hi bp (by simp [br,ar,refAddr])) ?_
  rintro c ⟨cp,cr,cm⟩
  apply ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.test (v := 0) cp
    (by simp [cr,br,ar,zero])).mono widen_kept).weaken
  rintro d ⟨dp,dr,dm⟩
  refine ⟨dp,?_,?_⟩
  · rw [dr,cr,br,ar]
    simp [idx]
  · rw [dm,cm,bm,am]
    rfl

theorem prepare (hi : i < 256) (start : Entry x i y) (found : Found y r z) :
    LeafCert ReleaseAll (finishCost r) z (fun u => u.pc = 0x2021dc ∧
      u.regs = Vector.set z.regs 0 (value r) ∧ Effects x i r u.ram) := by
  have ram := found.ram.trans start.ram
  cases r with
  | none =>
    apply ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.exhausted
      found.path).mono widen_kept).weaken
    rintro u ⟨pc,regs,m⟩
    exact ⟨pc,regs,m.trans ram,fun _ e => nomatch e⟩
  | some j =>
    have kind : z.regs[1] = 0 ∨ z.regs[1] = 1 := by
      rw [found.keep 1 (by decide) (by decide)]
      exact start.kind
    have refAddr := (found.keep 8 (by decide) (by decide)).trans start.refAddr
    have same : args z = args x := by
      unfold args
      rw [found.keep 7 (by decide) (by decide),found.keep 6 (by decide) (by decide),
        found.keep 2 (by decide) (by decide),start.keep 7 (by decide) (by decide),
        start.keep 6 (by decide) (by decide),start.keep 2 (by decide) (by decide)]
    apply (install hi kind refAddr found.path).weaken
    rintro u ⟨pc,regs,m⟩
    refine ⟨pc,regs,?_,?_⟩
    · rw [m,same,ram]; rfl
    · intro k eq
      obtain rfl := Option.some.inj eq
      obtain ⟨_,hj,_,_,_,free⟩ := found.path
      rw [ram,readPush x hj] at free
      exact ⟨hj,free⟩

theorem finish (hi : i < 256) (start : Entry x i y) (found : Found y r z) :
    LeafCert ReleaseAll (finishCost r) z (AtPop x i r) := by
  apply (prepare hi start found).weaken
  rintro u ⟨pc,regs,effects⟩
  refine ⟨pc,by simp [regs],?_,?_,effects⟩
  · simpa [regs] using (found.keep 4 (by decide) (by decide)).trans start.sp
  · intro k hk free
    have nz : 0 ≠ k := fun eq => free (by simp [eq])
    have keep : k ∉ [9,10,11] := by simp at free; simp; omega
    simpa [regs,nz] using (found.keep k hk keep).trans (start.keep k hk free)

theorem run (hi : i < 256) (pc : x.pc = 0x202160) (sp : x.regs[4] = 0x123fec8)
    (kind : x.regs[7] = 1 ∨ x.regs[7] = 2)
    (obj : x.regs[6].setWidth 32 = BitVec.ofNat 32 i)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203e75) :
    LeafCert ReleaseAll (cost x.ram) x (Post x i (firstUnused x.ram 0 128)) := by
  unfold cost
  refine AvoidCert.bind (entry hi pc sp kind obj) ?_
  intro y start
  refine AvoidCert.bind
    ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.search start).mono
      widen_kept) ?_
  intro z found
  exact AvoidCert.bind (finish hi start found) fun _ s =>
    (Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.leave hi ret s).mono widen_kept

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile.Lift
