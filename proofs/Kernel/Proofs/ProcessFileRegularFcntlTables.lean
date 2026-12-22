import Kernel.Proofs.ProcessFileRegularFcntl
import Kernel.Proofs.ProcessFileRegularLiveRow
import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFilePoolInode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.ProcessRun (fieldAddr field_nat)
open ProcessView.Files (Description)
open ProcessFilePool.Accounting (Same)
open SlotModel.FsRun.Fcntl (Updates Action ref_nat)
open SlotModel.DwordCompare.Write (position)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x : View} {i : Fin 16} {r : Ram} {a : Action}

omit [Kernel.Proofs.NetworkConfig] in
private theorem fcntlPosition (upd : Updates x i 0x200cae r a) (k : Description) :
    position r k = position x.ram k := by
  have base : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := FsRun.file_nat k.isLt
  unfold position
  apply upd.fixed.load (n := 64)
  refine Inside.plus (a := ofileAddr k.val) (k := 16) (by omega) (by omega) ?_
  intro p lo hi
  refine ⟨by omega,by omega,?_⟩
  intro d _ ok
  have addr := ref_nat ok
  have nz := ok.1
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem fcntlLive (bal : FsRun.Balanced x.ram) (upd : Updates x i 0x200cae r a)
    (old : LiveTables x.ram) : LiveTables r := by
  refine old.transport (Survive.of_frame (upd.above.mono ?_)) ?_
    (fun k _ _ _ _ => .inl (fcntlPosition upd k))
  · intro p hp
    unfold Window at hp
    exact ⟨by omega,by omega⟩
  intro k busy
  exact ⟨fun z => busy ((upd.liveRefs bal k).mpr z),upd.kind k,upd.obj k⟩

theorem fcntlHandler (occ : AtUser Occupied) (answer : AfterAnswer LiveTables) :
    Handler (fun nr => nr = 29) :=
  handlerOfLive (select := fun nr => nr = 29) occ
    (fcntlSaved (P := LiveTables) LiveTables.replyFrame fcntlLive answer)

omit [Kernel.Proofs.NetworkConfig] in
theorem Holders.fcntlUpdate (bal : FsRun.Balanced x.ram) (upd : Updates x i 0x200cae r a)
    (old : Holders.account x.ram) : Holders.account r := by
  have high (u : Nat) (hi : u < 256) : Same x.ram r u := by
    apply Same.slot hi
    apply upd.above.mono
    intro p hp
    have := inodeAddr_bounds hi
    unfold Window at hp
    exact ⟨by omega,by omega⟩
  have word (v : Fin 16) {off : Nat} (choice : off = 688 ∨ off = 724) :
      memLoad r (fieldAddr v off) 32 = memLoad x.ram (fieldAddr v off) 32 := by
    apply (SlotModel.FsRun.Fcntl.Sys.Updates.low upd).load
    unfold Inside
    rw [field_nat v (by omega)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact .inr ⟨v,by unfold Window; omega⟩
  refine Holders.kept old (fun _ h => (high _ h).2) (fun _ h => (high _ h).1)
    (Holders.sameDescriptions fun k => ⟨upd.liveRefs bal k,upd.kind k,upd.obj k⟩) ?_
  refine Holders.sameDirs ?_ (fun v => word v (.inr rfl))
  intro v
  unfold Holders.active SlotModel.Schedule.stateWord
  rw [word v (.inl rfl)]

end Kernel.Proofs.Direct.ProcessFiles.Regular
