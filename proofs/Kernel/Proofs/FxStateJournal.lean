import Kernel.Proofs.FxStateStores
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
set_option backward.isDefEq.lazyWhnfCore false

def writes (i : Fin 16) (s : BusCpu) : List Write :=
  (Runtime.intRange 0 35).map (fun k => field i k s)

def ram (ds : List Write) (m : Ram) : Ram :=
  ds.foldl (fun r d => d.ram r) m

def journal (ds : List Write) := ds.flatMap Write.journal

def kinds : List Write → List String
  | [] => []
  | .none :: ds => kinds ds
  | .store _ _ :: ds => kinds ds ++ ["store"]

def advance (o : Runtime.Oracle) : List Write → Runtime.Oracle
  | [] => o
  | .none :: ds => advance o ds
  | .store _ _ :: ds => advance (oracleSkip o 464) ds

def effects (s : BusCpu) (ds : List Write) : BusCpu :=
  {s with
    external := {s.external with
      ram := ram ds s.external.ram
      storesRev := (journal ds).reverse ++ s.external.storesRev}
    traceEventsRev := (kinds ds).map (fun k => ("isa.memory",k)) ++ s.traceEventsRev
    oracle := advance s.oracle ds}

theorem fields_ok (i : Fin 16) (s : BusCpu) : ∀ d ∈ writes i s, permitted i d := by
  intro d hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  exact field_ok i k s (in_loop hk)

private theorem field_issue (i : Fin 16) (k : Int) (s : BusCpu) (d : Write) :
    field i k (issue s d) = field i k s := by cases d <;> rfl

private theorem freeze (i : Fin 16) (s : BusCpu) (xs : List Int) :
    xs.foldl (fun t k => step i k t) s = (xs.map (fun k => field i k s)).foldl issue s := by
  induction xs generalizing s with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
    simp only [step,field_issue]

private theorem project (i : Fin 16) (s : BusCpu) (ds : List Write)
    (ok : ∀ d ∈ ds, permitted i d) :
    ds.foldl issue s = effects s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,ih _ (fun w hw => ok w (.tail _ hw))]
    have hd := ok d (.head _)
    cases d with
    | none => rfl
    | store a v =>
      have hw := Write.log (permitted_allowed hd) s.external
      simp only [Write.bus,Write.journal] at hw
      simp only [effects,issue,dataAccess,ram,List.foldl_cons,Write.ram,bus_store_ram,
        BusMemory.status,hw.1,hw.2,journal,List.flatMap_cons,Write.journal,
        List.reverse_append,List.append_assoc,kinds,List.map_append,advance]
      rfl

theorem execute (i : Fin 16) (s : BusCpu) :
    (Runtime.intRange 0 35).foldl (fun t k => step i k t) s = effects s (writes i s) :=
  (freeze i s _).trans (project i s _ (fields_ok i s))

theorem dest (i : Fin 16) (s : BusCpu) {p : Addr} {b : UInt8}
    (h : (p,b) ∈ journal (writes i s)) : region i p := by
  obtain ⟨d,hd,hx⟩ := List.mem_flatMap.mp h
  have ok := fields_ok i s d hd
  cases d with
  | none => cases hx
  | store a v =>
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hx
    exact ok.1.byte j hj

theorem frame (i : Fin 16) (s : BusCpu) (m : Ram) :
    Frame (fun p => ¬region i p) m (ram (writes i s) m) := by
  apply Frame.list
  intro d hd r
  have ok := fields_ok i s d hd
  cases d with
  | none => exact Frame.refl _
  | store a v =>
    exact fun p hp => memStore_getElem?_of_ne r a v p
      (fun j hj he => hp (he ▸ ok.1.byte j hj))

theorem preserves {P : Addr → Prop} {m r : Ram} (h : Frame P m r) (ds : List Write) :
    Frame P (ram ds m) (ram ds r) := by
  induction ds generalizing m r with
  | nil => exact h
  | cons d ds ih =>
    cases d with
    | none => exact ih h
    | store a v => exact ih (h.storeBoth a v)

theorem present {m : Ram} (h : Present m) (ds : List Write) : Present (ram ds m) := by
  induction ds generalizing m with
  | nil => exact h
  | cons d ds ih => exact ih (d.present h)

private def xmmKeys : List Int := (List.finRange 16).map (fun j => 20+(j.val : Int))

private theorem xmm_past (i : Fin 16) (s : BusCpu) (r : Fin 16) (m : Ram) :
    memLoad ((field i (20+(r.val : Int)) s).ram m) (slot i + 24) 32 =
      memLoad m (slot i + 24) 32 := by
  have eq : field i (20+(r.val : Int)) s =
      .store (slot i + BitVec.ofNat 64 (160 + r.val*16)) (xmmValue s (r.val : Int)) := by
    finite_cases r <;> rfl
  rw [eq]
  apply read_past
  have := slot_bounds i
  have d := addr_sum (slot i) (160 + r.val*16) (by omega)
  have a : (slot i + 24).toNat = (slot i).toNat + 24 := addr_sum (slot i) 24 (by omega)
  change Separate _ 16 _ 4
  unfold Separate
  omega

private theorem tail_past (i : Fin 16) (s : BusCpu) (m : Ram) (xs : List Int)
    (keys : ∀ k ∈ xs, k ∈ xmmKeys) :
    memLoad (ram (xs.map (fun k => field i k s)) m) (slot i + 24) 32 =
      memLoad m (slot i + 24) 32 := by
  induction xs generalizing m with
  | nil => rfl
  | cons k xs ih =>
    have h := keys k (.head _)
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact (ih _ (fun j hj => keys j (.tail _ hj))).trans (xmm_past i s r m)

theorem mxcsr (i : Fin 16) (s : BusCpu) (m : Ram) :
    memLoad (ram (writes i s) m) (slot i + 24) 32 = s.MXCSR := by
  have split : Runtime.intRange 0 35 = Runtime.intRange 0 18 ++ 19 :: xmmKeys := by decide +kernel
  unfold writes ram
  rw [split,List.map_append,List.map_cons,List.foldl_append,List.foldl_cons]
  refine (tail_past i s _ xmmKeys (fun _ h => h)).trans ?_
  exact memLoad_memStore_of_le _ (slot i + 24) (by decide) (by decide) s.MXCSR

end Kernel.Proofs.Direct.FxState.Save
