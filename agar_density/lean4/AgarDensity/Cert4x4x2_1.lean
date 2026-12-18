import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_1 : ByteArray := buildReachChunk 1

theorem reach_chunk_1 : checkReachChunk 1 bs44_1 = true := by
  native_decide

theorem score_chunk_1 : checkScoreChunk 1 bs44_1 = true := by
  native_decide

end AgarDensity
