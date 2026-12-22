import Kernel.Proofs.ProcessFilePoolClear
import Kernel.Proofs.ProcessFilePoolPut
import Kernel.Proofs.SlotClosePlan

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Pool
open Kernel.Proofs.Direct.ProcessFilePool (Tracked)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {i : Fin 16} {d : Fin 32} {s dest : Addr} {words : Nat} {x y z : View} {U : Fin 4 → Prop}

theorem invoke (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (nz : handle x.ram i d ≠ 0) (h : Cleared x i d y) (c : Called y s (selected x.ram i d) z)
    (keep : ∀ q, U q → UsedAt (putMemory (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8)
      x.regs[3] (selected x.ram i d)) q) :
    Tracked (Close.Reap.ReleaseP U) OtherSite
      (putCost (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8) x.regs[3] (selected x.ram i d))
      z (Released x i d s words) := by
  have bx := (c.keep 3 (by decide) (by decide)).trans (h.keep 3 (by decide) (by decide))
  have ram : z.ram = entryRam x.ram i d s x.regs[5] := by
    rw [c.ram,h.ram,h.keep 5 (by decide) (by decide)]
    rfl
  have tables : FdTables z.ram := by
    rw [ram]
    exact (entry_tables st _ _ _ _).1 v.tables
  have inv : RamfsInv words z.ram := by
    rw [ram]
    exact entry_inv st v.inv i d _
  have live : (openFile z.ram (selected x.ram i d)).refs ≠ 0 := by
    rw [ram,same_file (entry_objects st _ _ _ _)]
    exact balanced_live v.bal (index_handle v.tables nz)
  have ret : memLoad z.ram (s-8-8) 64 = 0x202b1d := by
    rw [ram]
    exact (pair_words st _ _).2
  have run := ProcessFilePool.ofilePut (U := U) live tables hw inv (nested st)
    (by decide : (0x202b1d : Addr).toNat < 2^30) c.pc c.sp c.arg ret
    (by rw [ram,c.bp,bx]; exact keep)
  rw [ram,c.bp,bx] at run
  apply run.weaken
  intro u hu
  refine ⟨hu.pc,hu.sp.trans (BitVec.sub_add_cancel _ _),?_,nz,?_⟩
  · intro k hk free
    simp at free
    exact (hu.keep k hk (by simp; omega)).trans
      ((c.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega)))
  · have e := hu.effect
    rw [ram,c.bp,bx] at e
    exact e

theorem release (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (sp : x.regs[4] = s) (nz : handle x.ram i d ≠ 0) (h : Cleared x i d y)
    (keep : ∀ q, U q → UsedAt (putMemory (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8)
      x.regs[3] (selected x.ram i d)) q) :
    Tracked (Close.Reap.ReleaseP U) OtherSite (releaseCost x.ram i d s x.regs[5] x.regs[3]) y
      (Released x i d s words) := by
  unfold releaseCost
  have step := Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.call
    h.pc ((h.keep 4 (by decide) (by decide)).trans sp) st h.ax (index_handle v.tables nz)
  exact (Tracked.journal (U := U) step).bind fun _ c => invoke v hw st nz h c keep

theorem sysClose (peer : i ≠ 1) (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x202ac0) (sp : x.regs[4] = s)
    (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x i s) q) :
    Tracked (Close.Reap.ReleaseP U) OtherSite (cost x i s) x (Exit x i s dest words) := by
  unfold cost
  apply (Tracked.journal (U := U)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.lookup pc arg)).bind
  intro y h
  by_cases ok : result x i = 0
  · rw [ite_eq_left ok]
    unfold output at keep
    rw [ite_eq_left ok] at keep
    obtain ⟨fd,nz⟩ := success ok
    have run := ProcessFilePool.clear (d := index x) peer (h.pc.trans (ite_eq_left ok))
      ((h.keep 7 (by decide) (by decide)).trans arg)
      ((h.keep 6 (by decide) (by decide)).trans fd) (by rw [h.ram]; exact nz)
    apply (run.mono fun _ hp => Close.Reap.ReleaseAll.of hp).bind
    intro z g
    have cleared : Cleared x i (index x) z :=
      ⟨g.pc,by rw [← h.ram]; exact g.ax,h.keep.trans g.keep,by rw [← h.ram]; exact g.ram⟩
    exact (release v hw st sp nz cleared keep).bind fun _ r =>
      Tracked.journal (U := U)
        (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.finish st low ret ok r)
  · rw [ite_eq_right ok]
    exact Tracked.journal (U := U)
      (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.invalid st low sp ret h ok)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Pool

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open SlotModel.FsRecovery.Close (ReleaseP)
set_option autoImplicit false

theorem trackedReply {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : SlotModel.SysTransition.Driver.Framed.Safe.Proof n x Q) :
    Tracked (NetRun.DenialVisit.Widen (ReleaseP U)) OtherSite n x Q := by
  have sites : Registry.PC.Avoid.OtherCert SlotModel.SysTransition.Driver.Framed.Protected n x Q :=
    SlotModel.FsRecovery.SysClose.avoid_sites h
      fun _ _ site => ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩
  apply (Tracked.files sites (fun _ file => .inl (.inl (.inr file)))).mono
  rintro p (keep | passive)
  · rcases ReleaseP.kept keep with role | files
    · exact .inl (.inl (.inl (.inl (.inr role))))
    exact .inl (.inl (.inr files))
  rcases SlotModel.SysTransition.Driver.Framed.fromGuard passive with g | w
  · exact .inl (.inl (.inl (.inl g)))
  exact .inr w

end Kernel.Proofs.Direct.ProcessFilePool

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Pool
open Kernel.Proofs.Direct.ProcessFilePool (Tracked trackedReply)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep
  AtSchedule raxCell stateCell)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y u : View} {i : Fin 16} {U : Fin 4 → Prop} {w : InitialWorld}

theorem handler (peer : i ≠ 1) (fresh : Fresh i u y) (handler : SysTransition.Handler y 5 0x200cae x)
    (rt : RuntimeTables w y.ram) (ready : memLoad y.ram (stateCell i) 32 = 1)
    (keep : ∀ q, U q → UsedAt (closedRam x i) q) :
    Tracked (Close.Reap.ReleaseP U) OtherSite (cost x i 0x123ff18 + 14) x
      (fun z => AtSchedule z ∧ RuntimeTables w z.ram ∧
        ∃ v, Exit x i 0x123ff18 0x200cae poolWords v ∧
          z.ram = memStore v.ram (raxCell i) (result x i)) := by
  have sp := (handler.keep 4 (by decide) (by decide)).trans fresh.spAt
  have arg := (handler.keep 7 (by decide) (by decide)).trans fresh.proc
  have bx := (handler.keep 3 (by decide) (by decide)).trans fresh.bx
  have stride := (handler.keep 15 (by decide) (by decide)).trans fresh.stride
  have ret := handler.word
  rw [sp] at ret
  have ram : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [handler.mem,SysTransition.pushed,fresh.spAt]; rfl
  have fr : Frame Direct.FsRun.Records y.ram x.ram := by
    rw [ram]
    intro p hp
    apply (Linked.store_frame y.ram 0x123ff10 y.regs[5] (by decide)).outside
    simp only [outside_cons,outside_nil,BitVec.reduceToNat]
    unfold Direct.FsRun.Records at hp
    omega
  have cur : memLoad x.ram (stateCell i) 32 = 1 := by
    have := SysTransition.state_nat i
    exact (fr.load ⟨by omega,by omega,fun _ _ _ => by unfold Direct.FsRun.Records; omega⟩).trans ready
  have marker : memLoad x.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ram]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have tables := rt.frame fr
  have pc : x.pc = 0x202ac0 := handler.pc
  apply (sysClose (U := U) peer (runtime_valid tables)
    (Nat.le_of_lt Direct.FsRun.pool_size.2.2) room fresh.low pc sp arg ret keep).bind
  intro v h
  apply (trackedReply (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking (h.reply bx stride)
    (h.marker marker) (h.ready cur) h.nonblocking)).weaken
  rintro z ⟨atSched,mem⟩
  refine ⟨atSched,?_,v,h,by rw [mem,h.ax]⟩
  rw [mem]
  exact returned_tables (h.runtime room tables) i _

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Pool
